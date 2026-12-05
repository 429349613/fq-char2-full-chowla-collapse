/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part5Char2PolyBridge
import Char2Chowla.Part9KernelMomentAndFullSpace
import Char2Chowla.Part14SmoothFactorAndFourRegionAssembly
import Char2Chowla.Part16EndToEndFullSpaceChowla
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Polynomial stratification, prime-polynomial counting and the real Region I/II strata

This module supplies, unconditionally over `(ZMod 2)[X]`, the geometric inputs that
`Part16` still had to assume:

* **S1** the unique squarefree `×` squarefull factorization `F = sqfreePart F * sqfullPart F`
  together with `Squarefree`, `IsSquarefull`, coprimality and uniqueness;
* **S2** the exact irreducible-polynomial count `I2 j`, the divisor identity
  `∑_{d ∣ j} d · I2 d = 2 ^ j` and the resulting unconditional prime-polynomial bounds;
* **S3** the smooth divisor part `smoothAllPart` and the `ω`-count `omegaSmoothGood`;
* **S4** the unconditional Rankin tail over `(ZMod 2)[X]`;
* **S5** the real Region I and Region II stratum bounds.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open Polynomial Finset

namespace Char2Chowla.Part17a

/-! ## S0. `(ZMod 2)[X]` is a normalization-rigid UFD -/

/-- In `𝔽₂` the only nonzero scalar is `1`. -/
private theorem zmod2_eq_one_of_ne_zero : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

/-- Every nonzero polynomial over `𝔽₂` is monic. -/
theorem monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  rw [Monic, leadingCoeff]
  exact zmod2_eq_one_of_ne_zero p.leadingCoeff (leadingCoeff_ne_zero.mpr hp)

/-- Normalization over `(ZMod 2)[X]` is the identity. -/
theorem normalize_zmod2 (p : (ZMod 2)[X]) : normalize p = p := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hp]
    have hlc : p.leadingCoeff = 1 := (monic_of_ne_zero hp).leadingCoeff
    rw [hlc, inv_one, map_one, mul_one]

/-- The unit group of `(ZMod 2)[X]` is trivial. -/
theorem subsingleton_units_zmod2_poly : Subsingleton (ZMod 2)[X]ˣ := by
  refine subsingleton_of_forall_eq 1 fun u => Units.ext ?_
  obtain ⟨r, hr, hC⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hr1 : r = 1 := zmod2_eq_one_of_ne_zero r hr.ne_zero
  rw [← hC, hr1, map_one]
  rfl

/-- Over `(ZMod 2)[X]` associated elements are equal. -/
theorem associated_eq_of_zmod2 {x y : (ZMod 2)[X]} (h : Associated x y) : x = y := by
  obtain ⟨u, hu⟩ := h
  have hsub : Subsingleton (ZMod 2)[X]ˣ := subsingleton_units_zmod2_poly
  have hu1 : (u : (ZMod 2)[X]) = 1 := by rw [hsub.elim u 1]; rfl
  rw [hu1, mul_one] at hu
  exact hu

/-- The normalized factorization of a nonzero polynomial multiplies back to it. -/
theorem prod_normalizedFactors_zmod2 {p : (ZMod 2)[X]} (hp : p ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors p).prod = p := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
  have hsub : Subsingleton (ZMod 2)[X]ˣ := subsingleton_units_zmod2_poly
  have hu1 : (u : (ZMod 2)[X]) = 1 := by rw [hsub.elim u 1]; rfl
  rw [hu1, mul_one] at hu
  exact hu

/-- The multiplicity of a prime in a polynomial. -/
noncomputable def mult (F : (ZMod 2)[X]) (P : (ZMod 2)[X]) : ℕ :=
  Multiset.count P (UniqueFactorizationMonoid.normalizedFactors F)

/-- `P ^ k ∣ x` iff the multiplicity of `P` in `x` is at least `k`. -/
theorem pow_dvd_iff_mult_le {P : (ZMod 2)[X]} (hP : Prime P) {x : (ZMod 2)[X]} (hx : x ≠ 0)
    (k : ℕ) : P ^ k ∣ x ↔ k ≤ mult x P := by
  have hPk : P ^ k ≠ 0 := pow_ne_zero k hP.ne_zero
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPk hx]
  rw [hP.irreducible.normalizedFactors_pow, normalize_zmod2, Multiset.le_iff_count]
  constructor
  · intro h
    have hP' := h P
    simp only [Multiset.count_replicate_self] at hP'
    exact hP'
  · intro h q
    have h' : k ≤ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors x) := h
    by_cases hq : q = P
    · subst hq
      simpa [Multiset.count_replicate_self] using h'
    · have hq' : ¬ P = q := fun h'' => hq h''.symm
      simp [Multiset.count_replicate, hq']

/-- `P ∣ x` iff the multiplicity of `P` in `x` is positive. -/
theorem dvd_iff_mult_pos {P : (ZMod 2)[X]} (hP : Prime P) {x : (ZMod 2)[X]} (hx : x ≠ 0) :
    P ∣ x ↔ 1 ≤ mult x P := by
  simpa using pow_dvd_iff_mult_le hP hx 1

/-- Membership in the normalized factorization is primality plus divisibility. -/
theorem mem_normalizedFactors_zmod2 {p x : (ZMod 2)[X]} (hx : x ≠ 0) :
    p ∈ UniqueFactorizationMonoid.normalizedFactors x ↔ Prime p ∧ p ∣ x := by
  have hsub : Subsingleton (ZMod 2)[X]ˣ := subsingleton_units_zmod2_poly
  exact UniqueFactorizationMonoid.mem_normalizedFactors_iff hx

/-- Two primes with one dividing the other are equal. -/
theorem prime_dvd_prime_eq {P Q : (ZMod 2)[X]} (hP : Prime P) (hQ : Prime Q) (h : P ∣ Q) :
    P = Q := by
  have hsub : Subsingleton (ZMod 2)[X]ˣ := subsingleton_units_zmod2_poly
  exact (prime_dvd_prime_iff_eq hP hQ).mp h

/-- Over a UFD irreducibility is primality. -/
theorem irreducible_iff_prime_zmod2 {P : (ZMod 2)[X]} : Irreducible P ↔ Prime P :=
  irreducible_iff_prime

/-- A prime dividing a finite product divides one of the factors. -/
theorem prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → (ZMod 2)[X]} {P : (ZMod 2)[X]} (hP : Prime P) (h : P ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, P ∣ f i := by
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty] at h; exact absurd h hP.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hP.dvd_or_dvd h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hi'⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩

/-! ## S1. The squarefree `×` squarefull stratification -/

/-- The finite support of the irreducible factorization of `F`. -/
noncomputable def irredSupp (F : (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  (UniqueFactorizationMonoid.normalizedFactors F).toFinset

/-- Every element of `irredSupp F` is prime. -/
theorem prime_of_mem_irredSupp {F Q : (ZMod 2)[X]} (hQ : Q ∈ irredSupp F) : Prime Q :=
  UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ)

/-- Elements of `irredSupp F` have positive multiplicity. -/
theorem mult_pos_of_mem_irredSupp {F Q : (ZMod 2)[X]} (hQ : Q ∈ irredSupp F) :
    1 ≤ mult F Q :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hQ)

/-- The squarefree part `M₁` of `F`: the product of the primes occurring with multiplicity `1`. -/
noncomputable def sqfreePart (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ irredSupp F, if mult F P = 1 then P else 1

/-- The squarefull part `H` of `F`: the product of `P ^ e` for the primes with `e ≥ 2`. -/
noncomputable def sqfullPart (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ irredSupp F, if mult F P = 1 then 1 else P ^ (mult F P)

/-- A polynomial is squarefull when every prime dividing it divides it at least twice. -/
def IsSquarefull (H : (ZMod 2)[X]) : Prop :=
  H ≠ 0 ∧ H.Monic ∧ ∀ P, Irreducible P → P ∣ H → P ^ 2 ∣ H

/-- The factorization of `F` over its irreducible support. -/
theorem eq_prod_irredSupp {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    F = ∏ P ∈ irredSupp F, P ^ (mult F P) :=
  (prod_normalizedFactors_zmod2 hF).symm.trans
    (Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors F))

/-- **The squarefree `×` squarefull factorization.** -/
theorem eq_sqfreePart_mul_sqfullPart {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    F = sqfreePart F * sqfullPart F := by
  refine (eq_prod_irredSupp hF).trans ?_
  have hsplit : (∏ P ∈ irredSupp F, P ^ (mult F P))
      = (∏ P ∈ irredSupp F, if mult F P = 1 then P else 1)
        * (∏ P ∈ irredSupp F, if mult F P = 1 then 1 else P ^ (mult F P)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    by_cases h : mult F P = 1
    · simp [h]
    · simp [h]
  exact hsplit

/-- The squarefree part is the product over the multiplicity-one primes. -/
theorem sqfreePart_eq_prod_filter (F : (ZMod 2)[X]) :
    sqfreePart F = ∏ P ∈ (irredSupp F).filter (fun P => mult F P = 1), P := by
  unfold sqfreePart
  rw [Finset.prod_filter]

/-- The squarefull part is the product of prime powers over the multiplicity `≥ 2` primes. -/
theorem sqfullPart_eq_prod_filter (F : (ZMod 2)[X]) :
    sqfullPart F =
      ∏ P ∈ (irredSupp F).filter (fun P => mult F P ≠ 1), P ^ (mult F P) := by
  unfold sqfullPart
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun P _ => ?_
  by_cases h : mult F P = 1
  · simp [h]
  · simp [h]

/-- The squarefree part is nonzero. -/
theorem sqfreePart_ne_zero (F : (ZMod 2)[X]) : sqfreePart F ≠ 0 := by
  rw [sqfreePart_eq_prod_filter]
  refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
  exact (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero

/-- The squarefull part is nonzero. -/
theorem sqfullPart_ne_zero (F : (ZMod 2)[X]) : sqfullPart F ≠ 0 := by
  rw [sqfullPart_eq_prod_filter]
  refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
  exact pow_ne_zero _ (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero

/-- **The squarefree part is squarefree.** -/
theorem sqfreePart_squarefree (F : (ZMod 2)[X]) : Squarefree (sqfreePart F) := by
  have hsub : Subsingleton (ZMod 2)[X]ˣ := subsingleton_units_zmod2_poly
  set S' := (irredSupp F).filter (fun P => mult F P = 1)
  have hprime' : ∀ p ∈ S'.val.map (fun P => P), Prime p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    exact prime_of_mem_irredSupp (Finset.mem_filter.mp hq).1
  have hnf : UniqueFactorizationMonoid.normalizedFactors (sqfreePart F) = S'.val := by
    rw [sqfreePart_eq_prod_filter]
    change UniqueFactorizationMonoid.normalizedFactors ((S'.val.map (fun P => P)).prod) = S'.val
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprime']
    exact Multiset.map_id' S'.val
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors (sqfreePart_ne_zero F),
    hnf]
  exact S'.nodup

/-- A prime dividing the squarefree part has multiplicity exactly one in `F`. -/
theorem mult_eq_one_of_prime_dvd_sqfreePart {F P : (ZMod 2)[X]} (hP : Prime P)
    (h : P ∣ sqfreePart F) : mult F P = 1 := by
  unfold sqfreePart at h
  obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod hP h
  by_cases hm : mult F Q = 1
  · simp only [hm, ↓reduceIte] at hPQ
    have heq : P = Q := prime_dvd_prime_eq hP (prime_of_mem_irredSupp hQ) hPQ
    rw [heq]
    exact hm
  · simp only [hm, ↓reduceIte] at hPQ
    exact absurd hPQ hP.not_dvd_one

/-- A prime dividing the squarefull part has multiplicity different from one in `F`. -/
theorem mult_ne_one_of_prime_dvd_sqfullPart {F P : (ZMod 2)[X]} (hP : Prime P)
    (h : P ∣ sqfullPart F) : mult F P ≠ 1 := by
  unfold sqfullPart at h
  obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod hP h
  by_cases hm : mult F Q = 1
  · simp only [hm, ↓reduceIte] at hPQ
    exact absurd hPQ hP.not_dvd_one
  · simp only [hm, ↓reduceIte] at hPQ
    have hdvd : P ∣ Q := hP.dvd_of_dvd_pow hPQ
    have heq : P = Q := prime_dvd_prime_eq hP (prime_of_mem_irredSupp hQ) hdvd
    rw [heq]
    exact hm

/-- **The squarefull part is squarefull.** -/
theorem sqfullPart_isSquarefull (F : (ZMod 2)[X]) : IsSquarefull (sqfullPart F) := by
  have hne : sqfullPart F ≠ 0 := sqfullPart_ne_zero F
  refine ⟨hne, monic_of_ne_zero hne, ?_⟩
  intro P hP hdiv
  have hP' : Prime P := irreducible_iff_prime_zmod2.mp hP
  rw [sqfullPart_eq_prod_filter] at hdiv ⊢
  obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod hP' hdiv
  have hQ' : Q ∈ irredSupp F := (Finset.mem_filter.mp hQ).1
  have hdvd : P ∣ Q := hP'.dvd_of_dvd_pow hPQ
  have heq : P = Q := prime_dvd_prime_eq hP' (prime_of_mem_irredSupp hQ') hdvd
  rw [heq]
  have h1 : 1 ≤ mult F Q := mult_pos_of_mem_irredSupp hQ'
  have hm : mult F Q ≠ 1 := (Finset.mem_filter.mp hQ).2
  have h2 : 2 ≤ mult F Q := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 hm.symm)
  exact dvd_trans (pow_dvd_pow Q h2)
    (Finset.dvd_prod_of_mem (fun Q => Q ^ mult F Q) hQ)

/-- **The squarefree and squarefull parts are coprime.** -/
theorem isCoprime_sqfreePart_sqfullPart (F : (ZMod 2)[X]) :
    IsCoprime (sqfreePart F) (sqfullPart F) := by
  have hrel : IsRelPrime (sqfreePart F) (sqfullPart F) := by
    rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (sqfreePart_ne_zero F)]
    intro d hd1 hd2 hdP
    exact mult_ne_one_of_prime_dvd_sqfullPart hdP hd2
      (mult_eq_one_of_prime_dvd_sqfreePart hdP hd1)
  exact hrel.isCoprime

/-- A prime divides the squarefree part exactly when it has multiplicity one. -/
theorem prime_dvd_sqfreePart_iff {F P : (ZMod 2)[X]} (hP : Prime P) :
    P ∣ sqfreePart F ↔ mult F P = 1 := by
  constructor
  · exact mult_eq_one_of_prime_dvd_sqfreePart hP
  · intro hm
    have hpos : 0 < mult F P := by rw [hm]; decide
    have hmem : P ∈ (irredSupp F).filter (fun P => mult F P = 1) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos), hm⟩
    rw [sqfreePart_eq_prod_filter]
    exact Finset.dvd_prod_of_mem (fun P => P) hmem

/-- Multiplicativity of the multiplicity. -/
theorem mult_mul {x y : (ZMod 2)[X]} (hx : x ≠ 0) (hy : y ≠ 0) (P : (ZMod 2)[X]) :
    mult (x * y) P = mult x P + mult y P := by
  unfold mult
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hx hy, Multiset.count_add]

/-- **Uniqueness of the squarefree `×` squarefull decomposition.**

If `F = M₁ * H` with `M₁` squarefree, `H` squarefull and `M₁`, `H` coprime, then
`M₁ = sqfreePart F` and `H = sqfullPart F`.  The coprimality hypothesis is essential: without it
`P ^ 3 = P * P ^ 2 = 1 * P ^ 3` gives two decompositions of the same squarefull polynomial. -/
theorem sqfree_sqfull_unique {F M₁ H : (ZMod 2)[X]} (hF : F ≠ 0) (hMH : F = M₁ * H)
    (hM₁ : Squarefree M₁) (hH : IsSquarefull H) (hcop : IsCoprime M₁ H) :
    M₁ = sqfreePart F ∧ H = sqfullPart F := by
  have hM₁0 : M₁ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hMH
    exact hF hMH
  have hH0 : H ≠ 0 := by
    intro h
    rw [h, mul_zero] at hMH
    exact hF hMH
  have hrel : IsRelPrime M₁ H := hcop.isRelPrime
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors M₁).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hM₁0).mp hM₁
  have hmultM : ∀ P : (ZMod 2)[X], mult M₁ P ≤ 1 := fun P =>
    Multiset.nodup_iff_count_le_one.mp hnodup P
  have hdivM : ∀ P : (ZMod 2)[X], Prime P → (P ∣ M₁ ↔ mult F P = 1) := by
    intro P hP
    constructor
    · intro hd
      have h1 : 1 ≤ mult M₁ P := (dvd_iff_mult_pos hP hM₁0).mp hd
      have hM1 : mult M₁ P = 1 := le_antisymm (hmultM P) h1
      have hnotH : ¬ P ∣ H := fun hH' => hP.not_isUnit (hrel hd hH')
      have hH0' : mult H P = 0 := by
        by_contra hne
        have hpos : 1 ≤ mult H P := Nat.one_le_iff_ne_zero.mpr hne
        exact hnotH ((dvd_iff_mult_pos hP hH0).mpr hpos)
      have hm := mult_mul hM₁0 hH0 P
      rw [← hMH] at hm
      omega
    · intro hm
      have hmm := mult_mul hM₁0 hH0 P
      rw [← hMH] at hmm
      by_cases hM1 : mult M₁ P = 0
      · have hH1 : mult H P = 1 := by omega
        have hdH : P ∣ H := (dvd_iff_mult_pos hP hH0).mpr (by omega)
        have hd2 : P ^ 2 ∣ H := hH.2.2 P hP.irreducible hdH
        have h2 : 2 ≤ mult H P := (pow_dvd_iff_mult_le hP hH0 2).mp hd2
        omega
      · have : 1 ≤ mult M₁ P := Nat.one_le_iff_ne_zero.mpr hM1
        exact (dvd_iff_mult_pos hP hM₁0).mpr this
  have hmem : ∀ P : (ZMod 2)[X],
      P ∈ UniqueFactorizationMonoid.normalizedFactors M₁ ↔
        P ∈ UniqueFactorizationMonoid.normalizedFactors (sqfreePart F) := by
    intro P
    rw [mem_normalizedFactors_zmod2 hM₁0, mem_normalizedFactors_zmod2 (sqfreePart_ne_zero F)]
    constructor
    · rintro ⟨hP, hd⟩
      exact ⟨hP, (prime_dvd_sqfreePart_iff hP).mpr ((hdivM P hP).mp hd)⟩
    · rintro ⟨hP, hd⟩
      exact ⟨hP, (hdivM P hP).mpr ((prime_dvd_sqfreePart_iff hP).mp hd)⟩
  have hnfM : UniqueFactorizationMonoid.normalizedFactors M₁ =
      UniqueFactorizationMonoid.normalizedFactors (sqfreePart F) :=
    (Multiset.Nodup.ext hnodup
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
        (sqfreePart_ne_zero F)).mp (sqfreePart_squarefree F))).mpr (fun P => hmem P)
  have hM₁eq : M₁ = sqfreePart F := associated_eq_of_zmod2
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hM₁0
      (sqfreePart_ne_zero F)).mpr hnfM)
  refine ⟨hM₁eq, ?_⟩
  have hmul : sqfreePart F * H = sqfreePart F * sqfullPart F := by
    calc sqfreePart F * H = M₁ * H := by rw [hM₁eq]
      _ = F := hMH.symm
      _ = sqfreePart F * sqfullPart F := eq_sqfreePart_mul_sqfullPart hF
  exact mul_left_cancel₀ (sqfreePart_ne_zero F) hmul

/-! ## S2. Exact irreducible-polynomial counting over `(ZMod 2)[X]` -/

/-- The finite set of monic irreducible polynomials of degree `j` over `𝔽₂`. -/
noncomputable def monicIrredFinset (j : ℕ) : Finset (ZMod 2)[X] :=
  open Classical in
  ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg j)).map
    ⟨Subtype.val, Subtype.val_injective⟩).filter (fun P => Irreducible P)

/-- `I2 j` is the number of monic irreducible polynomials of degree `j` over `𝔽₂`. -/
noncomputable def I2 (j : ℕ) : ℕ := (monicIrredFinset j).card

/-- Characterization of `monicIrredFinset j`. -/
theorem mem_monicIrredFinset {j : ℕ} {P : (ZMod 2)[X]} :
    P ∈ monicIrredFinset j ↔ Irreducible P ∧ P.natDegree = j := by
  unfold monicIrredFinset
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨p, _, rfl⟩, hirr⟩
    exact ⟨hirr, p.2.2⟩
  · rintro ⟨hirr, hdeg⟩
    exact ⟨⟨⟨P, monic_of_ne_zero hirr.ne_zero, hdeg⟩, Finset.mem_univ _, rfl⟩, hirr⟩

/-- `1 < 2 ^ j` for `j ≥ 1`. -/
private theorem one_lt_two_pow_of_pos {j : ℕ} (hj : 1 ≤ j) : 1 < 2 ^ j := by
  calc (1 : ℕ) < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj

/-- The derivative of `X ^ (2 ^ j) - X` over `𝔽₂` is `1` for `j ≥ 1`. -/
theorem derivative_X_pow_two_pow_sub_X {j : ℕ} (hj : 1 ≤ j) :
    derivative (X ^ (2 ^ j) - X : (ZMod 2)[X]) = 1 := by
  rw [derivative_sub, derivative_X_pow, derivative_X]
  have h2 : ((2 ^ j : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_pow (by omega)]
  have hneg : (-1 : (ZMod 2)[X]) = 1 := by
    calc (-1 : (ZMod 2)[X]) = -C 1 := by simp
      _ = C (-1 : ZMod 2) := (map_neg C 1).symm
      _ = C 1 := by congr 1
      _ = 1 := map_one C
  rw [h2, map_zero, zero_mul, zero_sub, hneg]

/-- `X ^ (2 ^ j) - X` is squarefree over `𝔽₂`. -/
theorem squarefree_X_pow_two_pow_sub_X {j : ℕ} (hj : 1 ≤ j) :
    Squarefree (X ^ (2 ^ j) - X : (ZMod 2)[X]) := by
  have hsep : (X ^ (2 ^ j) - X : (ZMod 2)[X]).Separable := by
    rw [Separable, derivative_X_pow_two_pow_sub_X hj]
    exact isCoprime_one_right
  exact hsep.squarefree

/-- **Key divisibility criterion.**  A monic irreducible `P` over `𝔽₂` divides
`X ^ (2 ^ j) - X` exactly when `P.natDegree ∣ j`. -/
theorem irreducible_dvd_X_pow_sub_X_iff {P : (ZMod 2)[X]} (hP : Irreducible P) {j : ℕ}
    (hj : 1 ≤ j) :
    P ∣ (X ^ (2 ^ j) - X : (ZMod 2)[X]) ↔ P.natDegree ∣ j := by
  constructor
  · intro hd
    have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set G := GaloisField 2 j
    have hcard : Nat.card G = 2 ^ j := GaloisField.card 2 j (by omega)
    have hfin : Module.finrank (ZMod 2) G = j := GaloisField.finrank 2 (by omega)
    have hsplit : Splits (Polynomial.map (algebraMap (ZMod 2) G)
        (X ^ (2 ^ j) - X : (ZMod 2)[X])) := by
      rw [← hcard]
      exact FiniteField.splits_X_pow_nat_card_sub_X (p := 2) (K := G)
    have hdvd_map : P.map (algebraMap (ZMod 2) G) ∣
        Polynomial.map (algebraMap (ZMod 2) G) (X ^ (2 ^ j) - X : (ZMod 2)[X]) :=
      Polynomial.map_dvd (algebraMap (ZMod 2) G) hd
    have hQ0 : (X ^ (2 ^ j) - X : (ZMod 2)[X]) ≠ 0 :=
      X_pow_sub_X_ne_zero (one_lt_two_pow_of_pos hj)
    have hmap0 : Polynomial.map (algebraMap (ZMod 2) G)
        (X ^ (2 ^ j) - X : (ZMod 2)[X]) ≠ 0 := by
      intro h
      exact hQ0 (Polynomial.map_injective _ (RingHom.injective _)
        (h.trans (Polynomial.map_zero _).symm))
    have hsplitP : Splits (P.map (algebraMap (ZMod 2) G)) :=
      Splits.of_dvd hsplit hmap0 hdvd_map
    have hdvd_fin : P.natDegree ∣ Module.finrank (ZMod 2) G :=
      Polynomial.Irreducible.natDegree_dvd_finrank hP hsplitP
    rwa [hfin] at hdvd_fin
  · intro hd
    have hP0 : P ≠ 0 := hP.ne_zero
    have hPmonic : P.Monic := monic_of_ne_zero hP0
    have hfact : Fact (Irreducible P) := ⟨hP⟩
    set A := AdjoinRoot P
    set α : A := AdjoinRoot.root P
    have hfinA : Module.finrank (ZMod 2) A = P.natDegree := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis (f := P) hP0),
        AdjoinRoot.powerBasis_dim hP0]
    have hmf : Module.Finite (ZMod 2) A := (AdjoinRoot.powerBasis (f := P) hP0).finite
    have hfinA' : Finite A := Module.finite_of_finite (ZMod 2)
    let instFintypeA : Fintype A := Fintype.ofFinite A
    have hcardA : Fintype.card A = 2 ^ P.natDegree := by
      have h : Fintype.card A = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) A :=
        Module.card_eq_pow_finrank
      rw [hfinA, ZMod.card] at h
      exact h
    have hpow : α ^ (2 ^ P.natDegree) = α := by
      have h := FiniteField.pow_card (α : A)
      rwa [hcardA] at h
    obtain ⟨k, hk⟩ := hd
    have hgen : ∀ m : ℕ, α ^ ((2 ^ P.natDegree) ^ m) = α := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_mul α ((2 ^ P.natDegree) ^ m) (2 ^ P.natDegree), ih, hpow]
    have hpowj : α ^ (2 ^ j) = α := by
      rw [hk, pow_mul]
      exact hgen k
    have haeval : aeval α (X ^ (2 ^ j) - X : (ZMod 2)[X]) = 0 := by
      simp [hpowj]
    have hmin : minpoly (ZMod 2) α = P := by
      rw [AdjoinRoot.minpoly_root hP0, hPmonic.leadingCoeff, inv_one, map_one, mul_one]
    rw [← hmin]
    exact minpoly.dvd (ZMod 2) α haeval

/-- **The divisor identity for the prime-polynomial count.**
`∑_{d ∣ j} d · I2 d = 2 ^ j` for every `j ≥ 1`. -/
theorem sum_divisors_mul_I2_eq_pow {j : ℕ} (hj : 1 ≤ j) :
    ∑ d ∈ j.divisors, d * I2 d = 2 ^ j := by
  set Q : (ZMod 2)[X] := X ^ (2 ^ j) - X
  have hQ0 : Q ≠ 0 := X_pow_sub_X_ne_zero (one_lt_two_pow_of_pos hj)
  have hQdeg : Q.natDegree = 2 ^ j := natDegree_X_pow_sub_X (one_lt_two_pow_of_pos hj)
  have hQsf : Squarefree Q := squarefree_X_pow_two_pow_sub_X hj
  set S := j.divisors.biUnion monicIrredFinset
  have hmemS : ∀ P : (ZMod 2)[X], P ∈ S ↔ Irreducible P ∧ P.natDegree ∣ j := by
    intro P
    constructor
    · intro hP
      obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
      have hdj : d ∣ j := (Nat.mem_divisors.mp hd).1
      have hPd' := mem_monicIrredFinset.mp hPd
      exact ⟨hPd'.1, hPd'.2 ▸ hdj⟩
    · rintro ⟨hirr, hd⟩
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Nat.mem_divisors.mpr ⟨hd, by omega⟩,
        mem_monicIrredFinset.mpr ⟨hirr, rfl⟩⟩
  have hnfS : UniqueFactorizationMonoid.normalizedFactors Q = S.val := by
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors Q).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hQ0).mp hQsf
    refine (Multiset.Nodup.ext hnodup S.nodup).mpr fun P => ?_
    rw [mem_normalizedFactors_zmod2 hQ0]
    change (Prime P ∧ P ∣ Q) ↔ P ∈ S
    rw [hmemS]
    constructor
    · rintro ⟨hP, hd⟩
      exact ⟨irreducible_iff_prime_zmod2.mpr hP,
        (irreducible_dvd_X_pow_sub_X_iff (irreducible_iff_prime_zmod2.mpr hP) hj).mp hd⟩
    · rintro ⟨hP, hd⟩
      exact ⟨irreducible_iff_prime_zmod2.mp hP,
        (irreducible_dvd_X_pow_sub_X_iff hP hj).mpr hd⟩
  have hQeq : Q = ∏ P ∈ S, P := by
    have h1 : Q = (UniqueFactorizationMonoid.normalizedFactors Q).prod :=
      (prod_normalizedFactors_zmod2 hQ0).symm
    rw [h1, hnfS]
    exact congrArg Multiset.prod (Multiset.map_id' S.val).symm
  have hSmonic : ∀ P ∈ S, P.Monic := fun P hP => monic_of_ne_zero (hmemS P |>.mp hP).1.ne_zero
  have hdegS : Q.natDegree = ∑ P ∈ S, P.natDegree := by
    rw [hQeq]
    exact Polynomial.natDegree_prod_of_monic S (fun P => P) hSmonic
  have hsumS : (∑ P ∈ S, P.natDegree) = ∑ d ∈ j.divisors, d * I2 d := by
    have hdisj : Set.PairwiseDisjoint (↑j.divisors : Set ℕ) monicIrredFinset := by
      intro d _ d' _ hne
      change Disjoint (monicIrredFinset d) (monicIrredFinset d')
      rw [Finset.disjoint_left]
      intro P hP hP'
      exact hne ((mem_monicIrredFinset.mp hP).2.symm.trans (mem_monicIrredFinset.mp hP').2)
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hconst : (∑ P ∈ monicIrredFinset d, P.natDegree) = ∑ _P ∈ monicIrredFinset d, d := by
      refine Finset.sum_congr rfl fun P hP => (mem_monicIrredFinset.mp hP).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [hQdeg] at hdegS
  omega

/-- **Unconditional upper bound for the prime-polynomial count.** -/
theorem I2_upper_bound {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) * (I2 j : ℝ) ≤ (2 : ℝ) ^ (j : ℝ) := by
  have hident : (2 : ℝ) ^ j = ∑ d ∈ j.divisors, (d : ℝ) * (I2 d : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_divisors_mul_I2_eq_pow hj)
    push_cast at h
    exact h.symm
  rw [Real.rpow_natCast, hident]
  have hmem : j ∈ j.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : (∑ d ∈ j.divisors, (d : ℝ) * (I2 d : ℝ))
      = (j : ℝ) * (I2 j : ℝ) + ∑ d ∈ j.divisors.erase j, (d : ℝ) * (I2 d : ℝ) :=
    (Finset.add_sum_erase j.divisors (fun d => (d : ℝ) * (I2 d : ℝ)) hmem).symm
  rw [hsplit]
  have hnn : (0 : ℝ) ≤ ∑ d ∈ j.divisors.erase j, (d : ℝ) * (I2 d : ℝ) := by
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _)
  linarith

/-- **Unconditional lower bound for the prime-polynomial count.** -/
theorem I2_lower_bound {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ (j : ℝ) - 2 * (2 : ℝ) ^ ((j : ℝ) / 2) ≤ (j : ℝ) * (I2 j : ℝ) := by
  have hident : (2 : ℝ) ^ j = ∑ d ∈ j.divisors, (d : ℝ) * (I2 d : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_divisors_mul_I2_eq_pow hj)
    push_cast at h
    exact h.symm
  have hmem : j ∈ j.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : (∑ d ∈ j.divisors, (d : ℝ) * (I2 d : ℝ))
      = (j : ℝ) * (I2 j : ℝ) + ∑ d ∈ j.divisors.erase j, (d : ℝ) * (I2 d : ℝ) :=
    (Finset.add_sum_erase j.divisors (fun d => (d : ℝ) * (I2 d : ℝ)) hmem).symm
  have hterm : ∀ d ∈ j.divisors.erase j, (d : ℝ) * (I2 d : ℝ) ≤ (2 : ℝ) ^ d := by
    intro d hd
    have hdj : d ∣ j := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
    have hd0 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · exact absurd hdj (by omega)
      · exact hpos
    have hle : (d : ℝ) * (I2 d : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) := I2_upper_bound hd0
    rwa [Real.rpow_natCast] at hle
  have hsub : j.divisors.erase j ⊆ Finset.range (j / 2 + 1) := by
    intro d hd
    have hdj : d ∣ j := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
    have hne : d ≠ j := Finset.ne_of_mem_erase hd
    obtain ⟨k, hk⟩ := hdj
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hk1 | hk2
      · interval_cases k
        · omega
        · omega
      · exact hk2
    rw [Finset.mem_range]
    have hle : d ≤ j / 2 := by
      rw [hk, Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      exact Nat.mul_le_mul_left d hk2
    exact Nat.lt_succ_of_le hle
  have hsum1 : (∑ d ∈ j.divisors.erase j, (d : ℝ) * (I2 d : ℝ))
      ≤ ∑ d ∈ j.divisors.erase j, (2 : ℝ) ^ d := Finset.sum_le_sum hterm
  have hsum2 : (∑ d ∈ j.divisors.erase j, (2 : ℝ) ^ d)
      ≤ ∑ d ∈ Finset.range (j / 2 + 1), (2 : ℝ) ^ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
  have hgeom : (∑ d ∈ Finset.range (j / 2 + 1), (2 : ℝ) ^ d) = (2 : ℝ) ^ (j / 2 + 1) - 1 := by
    have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (j / 2 + 1)
    have h' : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h', div_one] at h
    exact h
  have hpow : (2 : ℝ) ^ (j / 2 + 1) ≤ 2 * (2 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [pow_succ]
    have hhalf : ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) / 2 := by
      have h2 : 2 * (j / 2) ≤ j := Nat.mul_div_le j 2
      have h3 : ((2 * (j / 2) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have hmono : (2 : ℝ) ^ ((j / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
    rw [Real.rpow_natCast] at hmono
    linarith
  have htail : (∑ d ∈ j.divisors.erase j, (d : ℝ) * (I2 d : ℝ))
      ≤ 2 * (2 : ℝ) ^ ((j : ℝ) / 2) := by
    have h1 : (∑ d ∈ j.divisors.erase j, (d : ℝ) * (I2 d : ℝ)) ≤ (2 : ℝ) ^ (j / 2 + 1) - 1 := by
      linarith [hsum1, hsum2, hgeom]
    linarith
  rw [Real.rpow_natCast, hident, hsplit]
  linarith

/-! ## S3. Smooth divisors, the `ω`-count and the counting of multiples -/

/-- The `y`-smooth primes: all monic irreducibles of degree `≤ y`. -/
noncomputable def smoothPrimes (y : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.Icc 1 y).biUnion monicIrredFinset

open Classical in
/-- The `y`-smooth primes dividing the shift `h₀`. -/
noncomputable def badPrimes (y : ℕ) (h₀ : (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  (smoothPrimes y).filter (fun P => P ∣ h₀)

/-- `D_sm^all(F)`: the product of the distinct primes dividing `F` of degree `≤ y`. -/
noncomputable def smoothAllPart (y : ℕ) (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ (irredSupp F).filter (fun P => P.natDegree ≤ y), P

open Classical in
/-- `#{P irreducible | P ∣ M ∧ ¬ P ∣ h₀ ∧ P.natDegree ≤ y}`. -/
noncomputable def omegaSmoothGood (y : ℕ) (h₀ M : (ZMod 2)[X]) : ℕ :=
  ((smoothPrimes y \ badPrimes y h₀).filter (fun P => P ∣ M)).card

theorem mem_smoothPrimes {y : ℕ} {P : (ZMod 2)[X]} :
    P ∈ smoothPrimes y ↔ Irreducible P ∧ P.natDegree ≤ y := by
  constructor
  · intro hP
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    have hPd' := mem_monicIrredFinset.mp hPd
    have hd' := Finset.mem_Icc.mp hd
    exact ⟨hPd'.1, hPd'.2 ▸ hd'.2⟩
  · rintro ⟨hirr, hle⟩
    have hpos : 1 ≤ P.natDegree := by
      have := Irreducible.natDegree_pos hirr
      omega
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hpos, hle⟩,
      mem_monicIrredFinset.mpr ⟨hirr, rfl⟩⟩

theorem prime_of_mem_smoothPrimes {y : ℕ} {P : (ZMod 2)[X]} (hP : P ∈ smoothPrimes y) :
    Prime P :=
  irreducible_iff_prime_zmod2.mp (mem_smoothPrimes.mp hP).1

theorem monic_of_mem_smoothPrimes {y : ℕ} {P : (ZMod 2)[X]} (hP : P ∈ smoothPrimes y) :
    P.Monic :=
  monic_of_ne_zero (prime_of_mem_smoothPrimes hP).ne_zero

/-- The product of a Finset of primes over `(ZMod 2)[X]` is monic. -/
theorem monic_prod_of_primes {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X])
    (hf : ∀ i ∈ s, Prime (f i)) : (∏ i ∈ s, f i).Monic := by
  refine monic_prod_of_monic s f fun i hi => ?_
  exact monic_of_ne_zero (hf i hi).ne_zero

/-- The smooth part of `F` divides `F`. -/
theorem smoothAllPart_dvd (y : ℕ) (F : (ZMod 2)[X]) : smoothAllPart y F ∣ F := by
  have hsub : Subsingleton (ZMod 2)[X]ˣ := subsingleton_units_zmod2_poly
  unfold smoothAllPart
  refine Finset.prod_primes_dvd F
    (fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1) fun P hP => ?_
  have hmem : P ∈ irredSupp F := (Finset.mem_filter.mp hP).1
  have hP' : Prime P := prime_of_mem_irredSupp hmem
  by_cases hF : F = 0
  · subst hF
    unfold irredSupp at hmem
    rw [UniqueFactorizationMonoid.normalizedFactors_zero] at hmem
    exact absurd hmem (Multiset.notMem_zero P)
  · exact (dvd_iff_mult_pos hP' hF).mpr (mult_pos_of_mem_irredSupp hmem)

/-- `c ^ |T|` as a subset expansion. -/
theorem pow_card_eq_sum_powerset (c : ℝ) (T : Finset (ZMod 2)[X]) :
    c ^ T.card = ∑ S ∈ T.powerset, ∏ _P ∈ S, (-(1 - c)) := by
  have h1 : c ^ T.card = ∏ _P ∈ T, (-(1 - c) + 1) := by
    rw [Finset.prod_const]
    congr 1
    ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one]

/-- A product of distinct primes divides `M` iff each of them divides `M`. -/
theorem prod_primes_dvd_iff (s : Finset (ZMod 2)[X]) (hs : ∀ P ∈ s, Prime P) (M : (ZMod 2)[X]) :
    (∏ P ∈ s, P) ∣ M ↔ ∀ P ∈ s, P ∣ M := by
  constructor
  · intro h P hP
    exact dvd_trans (Finset.dvd_prod_of_mem (fun P => P) hP) h
  · intro h
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haP : Prime a := hs a (Finset.mem_insert_self a s)
      have hsP : ∀ P ∈ s, Prime P := fun P hP => hs P (Finset.mem_insert_of_mem hP)
      have hns : ∏ P ∈ s, P ∣ M := ih hsP (fun P hP => h P (Finset.mem_insert_of_mem hP))
      have haM : a ∣ M := h a (Finset.mem_insert_self a s)
      have hanot : ¬ a ∣ ∏ P ∈ s, P := by
        intro hd
        obtain ⟨Q, hQ, haQ⟩ := prime_dvd_finset_prod haP hd
        have heq : a = Q := prime_dvd_prime_eq haP (hsP Q hQ) haQ
        exact ha (heq ▸ hQ)
      obtain ⟨v, hv⟩ := hns
      have hav : a ∣ v := by
        have h1 : a ∣ v * ∏ P ∈ s, P := by
          rw [mul_comm, ← hv]
          exact haM
        rcases haP.dvd_or_dvd h1 with h2 | h3
        · exact h2
        · exact absurd h3 hanot
      obtain ⟨w, hw⟩ := hav
      refine ⟨w, ?_⟩
      rw [hv, hw]
      ring

open Classical in
/-- **The finite inclusion–exclusion identity.** -/
theorem omegaSmoothGood_pow_eq_sum (y : ℕ) (h₀ M : (ZMod 2)[X]) (c : ℝ) :
    c ^ (omegaSmoothGood y h₀ M)
      = ∑ S ∈ (smoothPrimes y \ badPrimes y h₀).powerset,
          (if (∏ P ∈ S, P) ∣ M then ∏ _P ∈ S, (-(1 - c)) else 0) := by
  set U := smoothPrimes y \ badPrimes y h₀
  set T := U.filter (fun P => P ∣ M)
  have hT : omegaSmoothGood y h₀ M = T.card := rfl
  have hUprime : ∀ P ∈ U, Prime P := fun P hP =>
    prime_of_mem_smoothPrimes (Finset.sdiff_subset hP)
  rw [hT, pow_card_eq_sum_powerset]
  have hsub : T.powerset ⊆ U.powerset :=
    Finset.powerset_mono.mpr (Finset.filter_subset (fun P => P ∣ M) U)
  have hiff : ∀ S ∈ U.powerset, (∏ P ∈ S, P) ∣ M ↔ S ⊆ T := by
    intro S hS
    have hSsub : S ⊆ U := Finset.mem_powerset.mp hS
    rw [prod_primes_dvd_iff S (fun P hP => hUprime P (hSsub hP)) M]
    constructor
    · intro h P hP
      exact Finset.mem_filter.mpr ⟨hSsub hP, h P hP⟩
    · intro h P hP
      exact (Finset.mem_filter.mp (h hP)).2
  have hsum : (∑ S ∈ U.powerset, (if (∏ P ∈ S, P) ∣ M then ∏ _P ∈ S, (-(1 - c)) else 0))
      = ∑ S ∈ T.powerset, ∏ _P ∈ S, (-(1 - c)) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun S hS => ?_
      simp only [(hiff S (hsub hS)).mpr (Finset.mem_powerset.mp hS), ↓reduceIte]
    · intro S hS hnot
      have hnd : ¬ (∏ P ∈ S, P) ∣ M :=
        fun h => hnot (Finset.mem_powerset.mpr ((hiff S hS).mp h))
      simp only [hnd, ↓reduceIte]
  exact hsum.symm

open Classical in
/-- The Finset of monic degree-`d` polynomials divisible by `D`. -/
noncomputable def dvdFinset (d : ℕ) (D : (ZMod 2)[X]) :
    Finset (Char2Chowla.Part16.MonicDeg d) :=
  Finset.univ.filter (fun M => D ∣ M.1)

/-- The number of monic degree-`d₁` polynomials divisible by a monic `D`. -/
theorem card_monicDeg_dvd (d₁ : ℕ) (D : (ZMod 2)[X]) (hD : D.Monic) :
    (dvdFinset d₁ D).card
      = if D.natDegree ≤ d₁ then 2 ^ (d₁ - D.natDegree) else 0 := by
  classical
  by_cases hle : D.natDegree ≤ d₁
  · simp only [hle, ↓reduceIte]
    have hD0 : D ≠ 0 := hD.ne_zero
    let φ : Char2Chowla.Part16.MonicDeg (d₁ - D.natDegree) →
        Char2Chowla.Part16.MonicDeg d₁ :=
      fun Q => ⟨D * Q.1, hD.mul Q.2.1, by
        rw [natDegree_mul hD0 Q.2.1.ne_zero, Q.2.2]
        omega⟩
    have hbij : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (d₁ - D.natDegree))).card
        = (dvdFinset d₁ D).card := by
      refine Finset.card_bij (fun Q _ => φ Q) ?_ ?_ ?_
      · intro Q _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right D Q.1⟩
      · intro Q₁ _ Q₂ _ h
        have h' : D * Q₁.1 = D * Q₂.1 := congrArg Subtype.val h
        exact Subtype.ext (mul_left_cancel₀ hD0 h')
      · intro M hM
        obtain ⟨_, hDM⟩ := Finset.mem_filter.mp hM
        obtain ⟨Q, hQ⟩ := hDM
        have hQm : Q.Monic := by
          have hMq : (D * Q).Monic := hQ ▸ M.2.1
          exact Monic.of_mul_monic_left hD hMq
        have hQd : Q.natDegree = d₁ - D.natDegree := by
          have h1 : M.1.natDegree = D.natDegree + Q.natDegree := by
            rw [hQ, natDegree_mul hD0 hQm.ne_zero]
          rw [M.2.2] at h1
          omega
        refine ⟨⟨Q, hQm, hQd⟩, Finset.mem_univ _, ?_⟩
        exact Subtype.ext hQ.symm
    rw [← hbij, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]
  · simp only [hle, ↓reduceIte]
    have hemp : dvdFinset d₁ D = ∅ := by
      unfold dvdFinset
      rw [Finset.filter_eq_empty_iff]
      intro M _ hDM
      obtain ⟨R, hR⟩ := hDM
      have hR0 : R ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hR
        exact M.2.1.ne_zero hR
      have hle' : D.natDegree ≤ M.1.natDegree := by
        rw [hR, natDegree_mul hD.ne_zero hR0]
        omega
      rw [M.2.2] at hle'
      omega
    rw [hemp, Finset.card_empty]

open Classical in
/-- The weighted count of monic degree-`d₁` multiples of `D`. -/
theorem sum_ite_dvd_monicDeg (d₁ : ℕ) (D : (ZMod 2)[X]) (hD : D.Monic) (x : ℝ) :
    (∑ M : Char2Chowla.Part16.MonicDeg d₁, (if D ∣ M.1 then x else 0))
      = (if D.natDegree ≤ d₁ then (2 : ℝ) ^ (d₁ - D.natDegree) else 0) * x := by
  have h1 : (∑ M : Char2Chowla.Part16.MonicDeg d₁, (if D ∣ M.1 then x else 0))
      = ∑ _M ∈ dvdFinset d₁ D, x := by
    unfold dvdFinset
    rw [Finset.sum_filter]
  rw [h1, Finset.sum_const, nsmul_eq_mul, card_monicDeg_dvd d₁ D hD]
  split_ifs
  · push_cast; ring
  · simp

/-! ## S4. The unconditional Rankin tail over `(ZMod 2)[X]` -/

/-- The smooth squarefree support of a polynomial. -/
noncomputable def smoothSupp (y : ℕ) (F : (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  (irredSupp F).filter (fun P => P.natDegree ≤ y)

theorem smoothSupp_subset_smoothPrimes (y : ℕ) (F : (ZMod 2)[X]) :
    smoothSupp y F ⊆ smoothPrimes y := by
  intro P hP
  obtain ⟨hPs, hPy⟩ := Finset.mem_filter.mp hP
  exact mem_smoothPrimes.mpr ⟨irreducible_iff_prime_zmod2.mpr (prime_of_mem_irredSupp hPs), hPy⟩

theorem natDegree_smoothAllPart (y : ℕ) (F : (ZMod 2)[X]) :
    (smoothAllPart y F).natDegree = ∑ P ∈ smoothSupp y F, P.natDegree := by
  unfold smoothAllPart smoothSupp
  refine Polynomial.natDegree_prod_of_monic _ _ fun P hP => ?_
  exact monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero

/-- The Rankin subset sum over the `y`-smooth primes. -/
noncomputable def rankinSum (y L : ℕ) : ℝ :=
  ∑ S ∈ (smoothPrimes y).powerset.filter (fun S => L < ∑ P ∈ S, P.natDegree),
    ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ))

/-- The Finset of monic degree-`d` polynomials with `y`-smooth squarefree degree `> L`. -/
noncomputable def smoothTailSet (d y L : ℕ) : Finset (Char2Chowla.Part16.MonicDeg d) :=
  (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
    (fun F₁ => L < (smoothAllPart y F₁.1).natDegree)

/-- The number of monic degree-`d` polynomials with `y`-smooth squarefree degree `> L`. -/
noncomputable def smoothTailCard (d y L : ℕ) : ℕ := (smoothTailSet d y L).card

/-- The smooth supports of the tail set are `y`-smooth subsets of degree `> L`. -/
theorem smoothSupp_mem_tail (d y L : ℕ) (F₁ : Char2Chowla.Part16.MonicDeg d)
    (hF₁ : F₁ ∈ smoothTailSet d y L) :
    smoothSupp y F₁.1 ∈ (smoothPrimes y).powerset.filter
      (fun S => L < ∑ P ∈ S, P.natDegree) := by
  have hL : L < (smoothAllPart y F₁.1).natDegree := (Finset.mem_filter.mp hF₁).2
  rw [natDegree_smoothAllPart] at hL
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (smoothSupp_subset_smoothPrimes y F₁.1), hL⟩

/-- The number of monic degree-`d` multiples of `∏ P ∈ S, P` is bounded by
`2 ^ d · ∏ P ∈ S, 2 ^ (-deg P)` for a set `S` of `y`-smooth primes. -/
theorem card_dvd_prod_le_rankinTerm (d y : ℕ) (S : Finset (ZMod 2)[X])
    (hSs : S ⊆ smoothPrimes y) :
    ((dvdFinset d (∏ P ∈ S, P)).card : ℝ)
      ≤ (2 : ℝ) ^ d * ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
  have hDmonic : (∏ P ∈ S, P).Monic :=
    monic_prod_of_primes S (fun P => P) (fun P hP => prime_of_mem_smoothPrimes (hSs hP))
  rw [card_monicDeg_dvd d (∏ P ∈ S, P) hDmonic]
  have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S (fun P => P)
      (fun P hP => monic_of_mem_smoothPrimes (hSs hP))
  by_cases hle : (∏ P ∈ S, P).natDegree ≤ d
  · simp only [hle, ↓reduceIte]
    have hsplit : (2 : ℝ) ^ (d - (∏ P ∈ S, P).natDegree)
        = (2 : ℝ) ^ d * (2 : ℝ) ^ (-((∏ P ∈ S, P).natDegree : ℝ)) := by
      have h1 : ((d - (∏ P ∈ S, P).natDegree : ℕ) : ℝ)
          = (d : ℝ) - ((∏ P ∈ S, P).natDegree : ℝ) := Nat.cast_sub hle
      rw [← Real.rpow_natCast, h1, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
    have hprod2 : (2 : ℝ) ^ (-((∏ P ∈ S, P).natDegree : ℝ))
        = ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
      rw [hDdeg, Nat.cast_sum, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Finset.sum_neg_distrib, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast
    rw [hsplit, hprod2]
  · simp only [hle, ↓reduceIte]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ d * ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
      positivity
    simpa using hnn

/-- The `y`-smooth squarefree tail count is bounded by the sum of the per-subset counts. -/
theorem smoothTailCard_le_sum_card (d y L : ℕ) :
    smoothTailCard d y L ≤ ∑ S ∈ (smoothPrimes y).powerset.filter
        (fun S => L < ∑ P ∈ S, P.natDegree),
        (dvdFinset d (∏ P ∈ S, P)).card := by
  classical
  set SS := (smoothPrimes y).powerset.filter (fun S => L < ∑ P ∈ S, P.natDegree)
  have hsub : smoothTailSet d y L ⊆ SS.biUnion (fun S => dvdFinset d (∏ P ∈ S, P)) := by
    intro F₁ hF₁
    refine Finset.mem_biUnion.mpr ⟨smoothSupp y F₁.1, smoothSupp_mem_tail d y L F₁ hF₁, ?_⟩
    unfold dvdFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hprod : (∏ P ∈ smoothSupp y F₁.1, P) = smoothAllPart y F₁.1 := rfl
    rw [hprod]
    exact smoothAllPart_dvd y F₁.1
  calc smoothTailCard d y L
      = (smoothTailSet d y L).card := rfl
    _ ≤ (SS.biUnion (fun S => dvdFinset d (∏ P ∈ S, P))).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ SS, (dvdFinset d (∏ P ∈ S, P)).card := Finset.card_biUnion_le

/-- **Unconditional Lemma 5.3.**  The normalized number of monic degree-`d` polynomials whose
`y`-smooth squarefree part has degree `> L` is bounded by the Rankin tail. -/
theorem rankin_smooth_squarefree_tail_zmod2
    {d y L : ℕ} (hy : 2 ≤ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (smoothTailCard d y L : ℝ) / (2 : ℝ) ^ d
      ≤ rankinSum y L
    ∧ rankinSum y L
      ≤ Real.exp (-α * (L : ℝ))
        * ∏ P ∈ smoothPrimes y,
            (1 + (2 : ℝ) ^ (-(P.natDegree : ℝ)) * Real.exp (α * (P.natDegree : ℝ)))
    ∧ rankinSum y L
      ≤ Real.exp (Real.exp 1) * (y : ℝ)
        * Real.exp (-α * (L : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
  have hcard : ∀ j, 1 ≤ j → j ≤ y →
      (((smoothPrimes y).filter (fun P => P.natDegree = j)).card : ℝ) * (j : ℝ)
        ≤ (2 : ℝ) ^ (j : ℝ) := by
    intro j hj1 hjy
    have hset : (smoothPrimes y).filter (fun P => P.natDegree = j) = monicIrredFinset j := by
      ext P
      simp only [Finset.mem_filter, mem_smoothPrimes, mem_monicIrredFinset]
      constructor
      · rintro ⟨⟨hirr, _⟩, hdeg⟩
        exact ⟨hirr, hdeg⟩
      · rintro ⟨hirr, hdeg⟩
        exact ⟨⟨hirr, hdeg ▸ hjy⟩, hdeg⟩
    rw [hset]
    have h := I2_upper_bound hj1
    have hI : (I2 j : ℝ) = ((monicIrredFinset j).card : ℝ) := rfl
    rw [← hI, mul_comm]
    exact h
  have hdeg1 : ∀ P ∈ smoothPrimes y, 1 ≤ P.natDegree := fun P hP => by
    have h := Irreducible.natDegree_pos (mem_smoothPrimes.mp hP).1
    omega
  have hdegy : ∀ P ∈ smoothPrimes y, P.natDegree ≤ y := fun P hP =>
    (mem_smoothPrimes.mp hP).2
  have htail := Char2Chowla.Part14.rankin_smooth_squarefree_tail (smoothPrimes y)
    (fun P => P.natDegree) (q := (2 : ℝ)) (by norm_num) hy hα0 hα1 L hdeg1 hdegy hcard
  refine ⟨?_, htail.1, htail.2⟩
  set SS := (smoothPrimes y).powerset.filter (fun S => L < ∑ P ∈ S, P.natDegree)
  have hcnt : (smoothTailCard d y L : ℝ)
      ≤ ∑ S ∈ SS, ((dvdFinset d (∏ P ∈ S, P)).card : ℝ) := by
    exact_mod_cast smoothTailCard_le_sum_card d y L
  have hterm : ∀ S ∈ SS,
      ((dvdFinset d (∏ P ∈ S, P)).card : ℝ)
        ≤ (2 : ℝ) ^ d * ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
    intro S hS
    exact card_dvd_prod_le_rankinTerm d y S
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  calc (smoothTailCard d y L : ℝ) / (2 : ℝ) ^ d
      ≤ (∑ S ∈ SS, (2 : ℝ) ^ d * ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ))) / (2 : ℝ) ^ d := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact le_trans hcnt (Finset.sum_le_sum hterm)
    _ = rankinSum y L := by
        rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (by positivity)]
        rfl

/-! ## S5. Real stratum bounds for Region I and Region II -/

/-- The polynomial Möbius function on `(ZMod 2)[X]` takes values in `{-1, 0, 1}`. -/
theorem abs_muZMod2_le_one (F : (ZMod 2)[X]) : |Char2Chowla.Part5.muZMod2 F| ≤ 1 := by
  by_cases h : Squarefree F
  · rw [Char2Chowla.Part5.mu_eq_pow_factors F h, abs_pow, abs_neg, abs_one, one_pow]
  · rw [Char2Chowla.Part5.mu_of_not_squarefree F h, abs_zero]
    exact zero_le_one

/-- The Frobenius box integrand is bounded by `1` in absolute value. -/
theorem abs_boxTerm_le_one (m : ℕ) (h₀ : (ZMod 2)[X]) (F₀ : Char2Chowla.Part16.MonicDeg m)
    (F₁ : Polynomial.degreeLT (ZMod 2) m) :
    |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ 1 := by
  unfold Char2Chowla.Part16.boxTerm
  push_cast
  rw [abs_mul, ← Int.cast_abs, ← Int.cast_abs]
  have h1 := abs_muZMod2_le_one (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)
  have h2 := abs_muZMod2_le_one
    (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2)
  have h3 : |Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)| *
      |Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2)| ≤ (1 : ℤ) := by
    calc |Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)| *
          |Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2)|
        ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by decide)
      _ = 1 := one_mul 1
  exact_mod_cast h3

/-- The number of nonzero polynomials of degree `< m` is at most `2 ^ m`. -/
theorem card_filter_degreeLT_le (m n : ℕ) :
    (Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
        F₁.1 ≠ 0 ∧ F₁.1.natDegree < n)).card ≤ 2 ^ n := by
  classical
  rw [← Fintype.card_subtype
    (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 ≠ 0 ∧ F₁.1.natDegree < n)]
  have hle : Fintype.card {F₁ : Polynomial.degreeLT (ZMod 2) m //
        F₁.1 ≠ 0 ∧ F₁.1.natDegree < n}
      ≤ Fintype.card (Polynomial.degreeLT (ZMod 2) n) := by
    refine Fintype.card_le_of_injective
      (fun F₁ => (⟨F₁.1.1, ?_⟩ : Polynomial.degreeLT (ZMod 2) n)) ?_
    · rw [mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr F₁.2.2)
    · intro a b hab
      have hab' : a.1.1 = b.1.1 :=
        congrArg (fun x : Polynomial.degreeLT (ZMod 2) n => x.1) hab
      exact Subtype.ext (Subtype.ext hab')
  rwa [Char2Chowla.Part16.card_degreeLT_zmod2] at hle

/-- **Region I real bound.**  The normalized Region I contribution is at most `2 ^ (-K)`. -/
theorem region_I_real_bound (h₀ : (ZMod 2)[X]) {m K : ℕ} (hm : 1 ≤ m) (hK : K ≤ m) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (2 : ℝ) ^ (-(K : ℝ)) := by
  classical
  set S₁ := Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
    F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K)
  have hterm : ∀ F₀ : Char2Chowla.Part16.MonicDeg m,
      (∑ F₁ ∈ S₁, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤ (S₁.card : ℝ) := by
    intro F₀
    calc (∑ F₁ ∈ S₁, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ _F₁ ∈ S₁, (1 : ℝ) :=
          Finset.sum_le_sum fun F₁ _ => abs_boxTerm_le_one m h₀ F₀ F₁
      _ = (S₁.card : ℝ) := by simp
  have hsum : (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ S₁, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ m * (S₁.card : ℝ) := by
    calc (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₁, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (S₁.card : ℝ) :=
          Finset.sum_le_sum fun F₀ _ => hterm F₀
      _ = (2 : ℝ) ^ m * (S₁.card : ℝ) := by
          simp [Char2Chowla.Part16.card_monic_deg_zmod2]
  have hcard : (S₁.card : ℝ) ≤ (2 : ℝ) ^ (m - K) := by
    have h := card_filter_degreeLT_le m (m - K)
    exact_mod_cast h
  have hkey : (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m - K))
      = (2 : ℝ) ^ (-(K : ℝ)) := by
    have h1 : (2 : ℝ) ^ m * (2 : ℝ) ^ (m - K) = (2 : ℝ) ^ (2 * m - K) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ^ (2 * m - K) * (2 : ℝ) ^ K = (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [h1, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      inv_eq_of_mul_eq_one_right]
    have hposM : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    calc (2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (2 * m - K))
        = (2 : ℝ) ^ (2 * m - K) * (2 : ℝ) ^ K / (2 : ℝ) ^ (2 * m) := by ring
      _ = (2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * m) := by rw [h2]
      _ = 1 := div_self hposM.ne'
  calc (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₁, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m - K)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_trans hsum (mul_le_mul_of_nonneg_left hcard (by positivity))
    _ = (2 : ℝ) ^ (-(K : ℝ)) := hkey

/-! ### The squarefull count via `H = A ^ 2 * B ^ 3` -/

/-- The Finset of monic polynomials of degree `n` over `𝔽₂`. -/
noncomputable def monicFinset (n : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg n)).map ⟨Subtype.val, Subtype.val_injective⟩

theorem card_monicFinset (n : ℕ) : (monicFinset n).card = 2 ^ n := by
  simp [monicFinset, Char2Chowla.Part16.card_monic_deg_zmod2]

theorem mem_monicFinset {n : ℕ} {P : (ZMod 2)[X]} :
    P ∈ monicFinset n ↔ P.Monic ∧ P.natDegree = n := by
  simp [monicFinset]

/-- The `A`-factor of the squarefull decomposition `H = A ^ 2 * B ^ 3`. -/
noncomputable def sqfullA (H : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ irredSupp H, P ^ ((mult H P - 3 * (if Odd (mult H P) then 1 else 0)) / 2)

/-- The squarefree `B`-factor of the squarefull decomposition `H = A ^ 2 * B ^ 3`. -/
noncomputable def sqfullB (H : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ irredSupp H, P ^ (if Odd (mult H P) then 1 else 0)

private theorem two_mul_div_add_three {m : ℕ} (hm : 2 ≤ m) :
    2 * ((m - 3 * (if Odd m then 1 else 0)) / 2) + 3 * (if Odd m then 1 else 0) = m := by
  by_cases h : Odd m
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ := h
    omega
  · simp only [h, ↓reduceIte]
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
    omega

/-- A product of distinct primes over `(ZMod 2)[X]` is squarefree. -/
theorem squarefree_prod_of_primes (S : Finset (ZMod 2)[X]) (hS : ∀ P ∈ S, Prime P) :
    Squarefree (∏ P ∈ S, P) := by
  have hsub : Subsingleton (ZMod 2)[X]ˣ := subsingleton_units_zmod2_poly
  have hprime' : ∀ p ∈ S.val.map (fun P => P), Prime p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    exact hS q hq
  have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ S, P) = S.val := by
    change UniqueFactorizationMonoid.normalizedFactors ((S.val.map (fun P => P)).prod) = S.val
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprime']
    exact Multiset.map_id' S.val
  have hne : (∏ P ∈ S, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P hP => (hS P hP).ne_zero
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hne, hnf]
  exact S.nodup

/-- **The `A ^ 2 * B ^ 3` decomposition of a squarefull polynomial.** -/
theorem sqfull_decomp {H : (ZMod 2)[X]} (hH : IsSquarefull H) :
    H = (sqfullA H) ^ 2 * (sqfullB H) ^ 3 ∧ Squarefree (sqfullB H) := by
  have hH0 : H ≠ 0 := hH.1
  have hmult2 : ∀ P ∈ irredSupp H, 2 ≤ mult H P := by
    intro P hP
    have hP' : Prime P := prime_of_mem_irredSupp hP
    have hdvd : P ∣ H := (dvd_iff_mult_pos hP' hH0).mpr (mult_pos_of_mem_irredSupp hP)
    have hdvd2 : P ^ 2 ∣ H := hH.2.2 P hP'.irreducible hdvd
    exact (pow_dvd_iff_mult_le hP' hH0 2).mp hdvd2
  refine ⟨?_, ?_⟩
  · refine (eq_prod_irredSupp hH0).trans ?_
    unfold sqfullA sqfullB
    have hA : (∏ P ∈ irredSupp H,
          P ^ ((mult H P - 3 * (if Odd (mult H P) then 1 else 0)) / 2)) ^ 2
        = ∏ P ∈ irredSupp H,
          P ^ (2 * ((mult H P - 3 * (if Odd (mult H P) then 1 else 0)) / 2)) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun _ _ => by rw [← pow_mul, mul_comm]
    have hB : (∏ P ∈ irredSupp H, P ^ (if Odd (mult H P) then 1 else 0)) ^ 3
        = ∏ P ∈ irredSupp H, P ^ (3 * (if Odd (mult H P) then 1 else 0)) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun _ _ => by rw [← pow_mul, mul_comm]
    rw [hA, hB, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP => ?_
    rw [← pow_add]
    congr 1
    have h2 := two_mul_div_add_three (hmult2 P hP)
    linarith
  · have hBeq : sqfullB H = ∏ P ∈ (irredSupp H).filter (fun P => Odd (mult H P)), P := by
      unfold sqfullB
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun P _ => ?_
      by_cases h : Odd (mult H P)
      · simp only [h, ↓reduceIte, pow_one]
      · simp only [h, ↓reduceIte, pow_zero]
    rw [hBeq]
    exact squarefree_prod_of_primes _
      (fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1)

/-- The factors `A` and `B` are monic. -/
theorem sqfullA_monic (H : (ZMod 2)[X]) : (sqfullA H).Monic :=
  monic_prod_of_monic _ _ fun _ hP =>
    (monic_of_ne_zero (prime_of_mem_irredSupp hP).ne_zero).pow _

theorem sqfullB_monic (H : (ZMod 2)[X]) : (sqfullB H).Monic :=
  monic_prod_of_monic _ _ fun _ hP =>
    (monic_of_ne_zero (prime_of_mem_irredSupp hP).ne_zero).pow _

/-- A geometric sum with ratio `0 ≤ r < 1` is bounded by `(1 − r)⁻¹`. -/
theorem geom_range_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq (by linarith : r ≠ 1) n]
  have h1 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    have hne : r - 1 ≠ 0 := by linarith
    have hne2 : 1 - r ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  rw [h1]
  have h2 : 1 - r ^ n ≤ 1 := by
    have : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  have h3 : (1 - r ^ n) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right h2 (by linarith : 0 ≤ 1 - r)
  rwa [one_div] at h3

open Classical in
/-- **The squarefull monic count.**  The number of monic squarefull polynomials of degree `h` is
at most `(1 − 2 ^ (−1/2))⁻¹ · 2 ^ (h/2)`. -/
theorem sqfull_monic_card_bound (h : ℕ) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
        (fun H => IsSquarefull H.1)).card : ℝ)
      ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2) := by
  classical
  set S := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
    (fun H => IsSquarefull H.1)
  set pairs := (Finset.range (h + 1) ×ˢ Finset.range (h + 1)).filter
    (fun p => 2 * p.1 + 3 * p.2 = h)
  set T := pairs.biUnion (fun p => monicFinset p.1 ×ˢ monicFinset p.2)
  let f : Char2Chowla.Part16.MonicDeg h → (ZMod 2)[X] × (ZMod 2)[X] :=
    fun H => (sqfullA H.1, sqfullB H.1)
  have hmaps : Set.MapsTo f (S : Set (Char2Chowla.Part16.MonicDeg h)) (T : Set _) := by
    intro H hH
    have hsq : IsSquarefull H.1 := (Finset.mem_filter.mp hH).2
    obtain ⟨hdec, _⟩ := sqfull_decomp hsq
    have hdeg : 2 * (sqfullA H.1).natDegree + 3 * (sqfullB H.1).natDegree = h := by
      have h1 : H.1.natDegree
          = (sqfullA H.1).natDegree * 2 + (sqfullB H.1).natDegree * 3 := by
        have hh : H.1 = (sqfullA H.1) ^ 2 * (sqfullB H.1) ^ 3 := hdec
        conv_lhs => rw [hh]
        rw [natDegree_mul (pow_ne_zero 2 (sqfullA_monic H.1).ne_zero)
          (pow_ne_zero 3 (sqfullB_monic H.1).ne_zero),
          (sqfullA_monic H.1).natDegree_pow, (sqfullB_monic H.1).natDegree_pow]
        ring
      rw [H.2.2] at h1
      linarith
    refine Finset.mem_biUnion.mpr
      ⟨((sqfullA H.1).natDegree, (sqfullB H.1).natDegree), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hdeg⟩
      · rw [Finset.mem_range]; omega
      · rw [Finset.mem_range]; omega
    · exact Finset.mem_product.mpr ⟨mem_monicFinset.mpr ⟨sqfullA_monic H.1, rfl⟩,
        mem_monicFinset.mpr ⟨sqfullB_monic H.1, rfl⟩⟩
  have hinj : (S : Set (Char2Chowla.Part16.MonicDeg h)).InjOn f := by
    intro H₁ hH₁ H₂ hH₂ heq
    obtain ⟨hA, hB⟩ := Prod.mk.inj heq
    have hd1 := (sqfull_decomp (Finset.mem_filter.mp hH₁).2).1
    have hd2 := (sqfull_decomp (Finset.mem_filter.mp hH₂).2).1
    exact Subtype.ext (by rw [hd1, hd2, hA, hB])
  have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hT : (T.card : ℝ) ≤ ∑ p ∈ pairs, (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2 := by
    have hnat : T.card ≤ ∑ p ∈ pairs, 2 ^ p.1 * 2 ^ p.2 := by
      calc T.card
          ≤ ∑ p ∈ pairs, (monicFinset p.1 ×ˢ monicFinset p.2).card := Finset.card_biUnion_le
        _ = ∑ p ∈ pairs, 2 ^ p.1 * 2 ^ p.2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_product, card_monicFinset, card_monicFinset]
    exact_mod_cast hnat
  have hpt : ∀ p ∈ pairs, (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2
      = (2 : ℝ) ^ ((h : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p.2 := by
    intro p hp
    have hp' : 2 * p.1 + 3 * p.2 = h := (Finset.mem_filter.mp hp).2
    have hexp : ((p.1 + p.2 : ℕ) : ℝ) = (h : ℝ) / 2 + (-(1 / 2 : ℝ)) * (p.2 : ℝ) := by
      have hh : ((2 * p.1 + 3 * p.2 : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast hp'
      push_cast at hh ⊢
      linarith
    rw [← pow_add, ← Real.rpow_natCast, hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hsum1 : (∑ p ∈ pairs, (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2)
      = (2 : ℝ) ^ ((h : ℝ) / 2) * ∑ p ∈ pairs, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p.2 := by
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  have hinj2 : (pairs : Set (ℕ × ℕ)).InjOn Prod.snd := by
    intro p hp q hq hpq
    have hp' : 2 * p.1 + 3 * p.2 = h := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq' : 2 * q.1 + 3 * q.2 = h := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    exact Prod.ext (by omega) hpq
  have himg : pairs.image Prod.snd ⊆ Finset.range (h + 1) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rw [Finset.mem_range]
    have := Finset.mem_range.mp hmem.2
    omega
  have hsum2 : (∑ p ∈ pairs, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p.2)
      ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have hnn : ∀ b ∈ Finset.range (h + 1), b ∉ pairs.image Prod.snd →
        (0 : ℝ) ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ b := fun _ _ _ => by positivity
    calc (∑ p ∈ pairs, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p.2)
        = ∑ b ∈ pairs.image Prod.snd, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ b :=
          (Finset.sum_image hinj2).symm
      _ ≤ ∑ b ∈ Finset.range (h + 1), ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ b :=
          Finset.sum_le_sum_of_subset_of_nonneg himg hnn
      _ ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
          refine geom_range_sum_le (by positivity) ?_ (h + 1)
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((h : ℝ) / 2) := by positivity
  calc (S.card : ℝ)
      ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ p ∈ pairs, (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2 := hT
    _ = (2 : ℝ) ^ ((h : ℝ) / 2) * ∑ p ∈ pairs, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p.2 := hsum1
    _ ≤ (2 : ℝ) ^ ((h : ℝ) / 2) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum2 hnn
    _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2) := by ring

/-- The Finset of monic squarefull polynomials of degree `h`. -/
noncomputable def sqfullPolyFinset (h : ℕ) : Finset (ZMod 2)[X] :=
  open Classical in
  ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
    (fun H => IsSquarefull H.1)).map ⟨Subtype.val, Subtype.val_injective⟩

open Classical in
theorem card_sqfullPolyFinset (h : ℕ) :
    (sqfullPolyFinset h).card
      = ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
          (fun H => IsSquarefull H.1)).card := by
  simp [sqfullPolyFinset]

theorem mem_sqfullPolyFinset {h : ℕ} {H : (ZMod 2)[X]} :
    H ∈ sqfullPolyFinset h ↔ IsSquarefull H ∧ H.natDegree = h := by
  simp only [sqfullPolyFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, hsq, hpeq⟩
    rw [← hpeq]
    exact ⟨hsq, p.2.2⟩
  · rintro ⟨hsq, hdeg⟩
    exact ⟨⟨H, hsq.2.1, hdeg⟩, hsq, rfl⟩

/-- The Finset of nonzero polynomials of degree `< n`. -/
noncomputable def nonzeroPolyFinset (n : ℕ) : Finset (ZMod 2)[X] :=
  open Classical in
  ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter
    (fun M₁ => M₁.1 ≠ 0)).map ⟨Subtype.val, Subtype.val_injective⟩

theorem card_nonzeroPolyFinset (n : ℕ) : (nonzeroPolyFinset n).card ≤ 2 ^ n := by
  calc (nonzeroPolyFinset n).card
      = ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter
          (fun M₁ => M₁.1 ≠ 0)).card := by simp [nonzeroPolyFinset]
    _ ≤ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]

theorem mem_nonzeroPolyFinset {n : ℕ} {M₁ : (ZMod 2)[X]} (hn : 1 ≤ n) :
    M₁ ∈ nonzeroPolyFinset n ↔ M₁ ≠ 0 ∧ M₁.natDegree < n := by
  simp only [nonzeroPolyFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, hp0, hpeq⟩
    rw [← hpeq]
    exact ⟨hp0, Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT p.2 hn⟩
  · rintro ⟨h0, hlt⟩
    exact ⟨⟨M₁, mem_degreeLT.mpr
      (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt))⟩, h0, rfl⟩

open Classical in
/-- **Region II real bound.**  The normalized Region II contribution, where the squarefull part of
the odd Frobenius half has degree `> hstar`, is at most `(1 − 2 ^ (−1/2))⁻² · 2 ^ (−hstar/2)`. -/
theorem region_II_real_bound (h₀ : (ZMod 2)[X]) {m K hstar : ℕ} (hhs : hstar < m) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
              hstar < (sqfullPart F₁.1).natDegree),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
  set C : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  set S₂ := Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
    1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
      hstar < (sqfullPart F₁.1).natDegree)
  set T := (Finset.Ico (hstar + 1) m).biUnion
    (fun h => sqfullPolyFinset h ×ˢ nonzeroPolyFinset (m - h))
  let f : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X] × (ZMod 2)[X] :=
    fun F₁ => (sqfullPart F₁.1, sqfreePart F₁.1)
  have hF₁0 : ∀ F₁ ∈ S₂, F₁.1 ≠ 0 := by
    intro F₁ hF₁ h0
    obtain ⟨_, _, hlt⟩ := (Finset.mem_filter.mp hF₁).2
    rw [h0] at hlt
    have hs0 : sqfullPart (0 : (ZMod 2)[X]) = 1 := by
      unfold sqfullPart irredSupp
      rw [UniqueFactorizationMonoid.normalizedFactors_zero]
      simp
    rw [hs0, natDegree_one] at hlt
    omega
  have hF₁deg : ∀ F₁ ∈ S₂, F₁.1.natDegree < m := by
    intro F₁ hF₁
    have h := (Finset.mem_filter.mp hF₁).2.1
    omega
  have hmaps : Set.MapsTo f (S₂ : Set (Polynomial.degreeLT (ZMod 2) m)) (T : Set _) := by
    intro F₁ hF₁
    have hF₁' : F₁ ∈ S₂ := Finset.mem_coe.mp hF₁
    have h0 := hF₁0 F₁ hF₁'
    have hdeg := hF₁deg F₁ hF₁'
    have hlt := (Finset.mem_filter.mp hF₁').2.2.2
    have hfac : F₁.1 = sqfreePart F₁.1 * sqfullPart F₁.1 :=
      eq_sqfreePart_mul_sqfullPart h0
    have hsplit : F₁.1.natDegree
        = (sqfreePart F₁.1).natDegree + (sqfullPart F₁.1).natDegree := by
      conv_lhs => rw [hfac]
      rw [natDegree_mul (sqfreePart_ne_zero F₁.1) (sqfullPart_ne_zero F₁.1)]
    refine Finset.mem_biUnion.mpr ⟨(sqfullPart F₁.1).natDegree, ?_, ?_⟩
    · refine Finset.mem_Ico.mpr ⟨hlt, ?_⟩
      have : (sqfullPart F₁.1).natDegree ≤ F₁.1.natDegree := by omega
      omega
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact mem_sqfullPolyFinset.mpr ⟨sqfullPart_isSquarefull F₁.1, rfl⟩
      · refine mem_nonzeroPolyFinset (by omega) |>.mpr ⟨sqfreePart_ne_zero F₁.1, ?_⟩
        have : (sqfreePart F₁.1).natDegree < m - (sqfullPart F₁.1).natDegree := by omega
        exact this
  have hinj : (S₂ : Set (Polynomial.degreeLT (ZMod 2) m)).InjOn f := by
    intro F₁ hF₁ F₁' hF₁' heq
    obtain ⟨hA, hB⟩ := Prod.mk.inj heq
    have h0 := hF₁0 F₁ (Finset.mem_coe.mp hF₁)
    have h0' := hF₁0 F₁' (Finset.mem_coe.mp hF₁')
    have hd1 := eq_sqfreePart_mul_sqfullPart h0
    have hd2 := eq_sqfreePart_mul_sqfullPart h0'
    exact Subtype.ext (by rw [hd1, hd2, hA, hB])
  have hcard : S₂.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hT : (T.card : ℝ) ≤ C * (2 : ℝ) ^ m * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) := by
    have hCnn : 0 ≤ C := by
      refine inv_nonneg.mpr ?_
      have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
      linarith
    have hnat : T.card ≤ ∑ h ∈ Finset.Ico (hstar + 1) m,
        (sqfullPolyFinset h).card * (nonzeroPolyFinset (m - h)).card := by
      have hb : ((Finset.Ico (hstar + 1) m).biUnion
          (fun h => sqfullPolyFinset h ×ˢ nonzeroPolyFinset (m - h))).card
          ≤ ∑ h ∈ Finset.Ico (hstar + 1) m,
            (sqfullPolyFinset h ×ˢ nonzeroPolyFinset (m - h)).card := Finset.card_biUnion_le
      simpa only [Finset.card_product] using hb
    have hreal : (T.card : ℝ) ≤ ∑ h ∈ Finset.Ico (hstar + 1) m,
        (C * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (m - h) := by
      calc (T.card : ℝ)
          ≤ (∑ h ∈ Finset.Ico (hstar + 1) m,
              (sqfullPolyFinset h).card * (nonzeroPolyFinset (m - h)).card : ℕ) := by
            exact_mod_cast hnat
        _ ≤ ∑ h ∈ Finset.Ico (hstar + 1) m,
              (C * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (m - h) := by
            push_cast
            refine Finset.sum_le_sum fun h _ => ?_
            have h1 : ((sqfullPolyFinset h).card : ℝ) ≤ C * (2 : ℝ) ^ ((h : ℝ) / 2) := by
              rw [card_sqfullPolyFinset]
              exact sqfull_monic_card_bound h
            have h2 : ((nonzeroPolyFinset (m - h)).card : ℝ) ≤ (2 : ℝ) ^ (m - h) := by
              exact_mod_cast card_nonzeroPolyFinset (m - h)
            exact mul_le_mul h1 h2 (Nat.cast_nonneg _)
              (mul_nonneg hCnn (by positivity))
    have hpt : ∀ h ∈ Finset.Ico (hstar + 1) m,
        (C * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (m - h)
          = C * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
      intro h hh
      have hhm : h ≤ m := Nat.le_of_lt (Finset.mem_Ico.mp hh).2
      have hsub : ((m - h : ℕ) : ℝ) = (m : ℝ) - (h : ℝ) := Nat.cast_sub hhm
      have hpos : (0 : ℝ) < 2 := by norm_num
      have h1 : (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) - (h : ℝ))
          = (2 : ℝ) ^ ((m : ℝ)) * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1
        ring
      calc C * (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ (m - h)
          = C * (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) - (h : ℝ)) := by
              rw [← Real.rpow_natCast, hsub]
        _ = C * ((2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) - (h : ℝ))) := by ring
        _ = C * ((2 : ℝ) ^ ((m : ℝ)) * (2 : ℝ) ^ (-(h : ℝ) / 2)) := by rw [h1]
        _ = C * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
              rw [Real.rpow_natCast]; ring
    have hsum1 : (∑ h ∈ Finset.Ico (hstar + 1) m,
          (C * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (m - h))
        = C * (2 : ℝ) ^ m * ∑ h ∈ Finset.Ico (hstar + 1) m, (2 : ℝ) ^ (-(h : ℝ) / 2) := by
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hgeom : (∑ h ∈ Finset.Ico (hstar + 1) m, (2 : ℝ) ^ (-(h : ℝ) / 2))
        ≤ C * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
      have hn : hstar + 1 + (m - 1 - hstar) = m := by omega
      have hb := Char2Chowla.Part16.region_II_weight_bound (q := (2 : ℝ)) (by norm_num)
        hstar (m - 1 - hstar)
      rw [hn] at hb
      exact hb
    calc (T.card : ℝ)
        ≤ ∑ h ∈ Finset.Ico (hstar + 1) m, (C * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (m - h) := hreal
      _ = C * (2 : ℝ) ^ m * ∑ h ∈ Finset.Ico (hstar + 1) m, (2 : ℝ) ^ (-(h : ℝ) / 2) := hsum1
      _ ≤ C * (2 : ℝ) ^ m * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCnn (by positivity))
  have hS₂ : (S₂.card : ℝ) ≤ C * (2 : ℝ) ^ m * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) := by
    have : (S₂.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hterm : ∀ F₀ : Char2Chowla.Part16.MonicDeg m,
      (∑ F₁ ∈ S₂, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤ (S₂.card : ℝ) := by
    intro F₀
    calc (∑ F₁ ∈ S₂, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ _F₁ ∈ S₂, (1 : ℝ) :=
          Finset.sum_le_sum fun F₁ _ => abs_boxTerm_le_one m h₀ F₀ F₁
      _ = (S₂.card : ℝ) := by simp
  have hsum : (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ S₂, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ m * (S₂.card : ℝ) := by
    calc (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₂, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (S₂.card : ℝ) :=
          Finset.sum_le_sum fun F₀ _ => hterm F₀
      _ = (2 : ℝ) ^ m * (S₂.card : ℝ) := by
          simp [Char2Chowla.Part16.card_monic_deg_zmod2]
  have hkey : (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (C * (2 : ℝ) ^ m * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2))))
      = C * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    have h2m : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    calc (1 / (2 : ℝ) ^ (2 * m)) *
          ((2 : ℝ) ^ m * (C * (2 : ℝ) ^ m * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2))))
        = C * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) / (2 : ℝ) ^ (2 * m) := by ring
      _ = C * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) := by
          rw [h2m, mul_div_cancel_right₀ _ hpos.ne']
  calc (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₂, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (C * (2 : ℝ) ^ m * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_trans hsum (mul_le_mul_of_nonneg_left hS₂ (by positivity))
    _ = C * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) := hkey
    _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
        simp only [C]
        ring

/-! ## S6. Unconditional Lemma 5.2 over `(ZMod 2)[X]` -/

/-- The coefficient `b_j` of the truncated smooth-factor generating function. -/
noncomputable def smoothCoeff (y : ℕ) (h₀ : (ZMod 2)[X]) (c : ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ ((smoothPrimes y \ badPrimes y h₀).powerset).filter
      (fun S => ∑ P ∈ S, P.natDegree = j),
    ∏ P ∈ S, (-(1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ)))

/-- The truncation degree of the smooth-factor generating function. -/
noncomputable def smoothTrunc (y d₁ : ℕ) : ℕ :=
  max d₁ (∑ P ∈ smoothPrimes y, P.natDegree)

open Classical in
/-- **Unconditional Lemma 5.2.**  The average of `c ^ ω` over the monic degree-`d₁` polynomials
satisfies the `Part14.smooth_factor_average_bound` estimate, with no `PowerSeries` input. -/
theorem smooth_factor_average_zmod2
    {y : ℕ} (hy : 2 ≤ y) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (d₁ : ℕ) :
    (1 / (2 : ℝ) ^ d₁) *
      ∑ M : Char2Chowla.Part16.MonicDeg d₁, c ^ (omegaSmoothGood y h₀ M.1)
      ≤ c ^ (-(h₀.natDegree : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c)))
        * (y : ℝ) ^ (-(1 - c))
        + Real.exp (Real.exp 1) * (y : ℝ)
          * Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
  set U := smoothPrimes y \ badPrimes y h₀
  set b := smoothCoeff y h₀ c
  set N := smoothTrunc y d₁
  set g : Finset (ZMod 2)[X] → ℝ := fun S => ∏ P ∈ S, (-(1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ)))
  have hUsub : U ⊆ smoothPrimes y := Finset.sdiff_subset
  have hUprime : ∀ P ∈ U, Prime P := fun P hP => prime_of_mem_smoothPrimes (hUsub hP)
  have hUmonic : ∀ P ∈ U, P.Monic := fun P hP => monic_of_mem_smoothPrimes (hUsub hP)
  have hdegS : ∀ S ∈ U.powerset, (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := by
    intro S hS
    have hSs : S ⊆ U := Finset.mem_powerset.mp hS
    exact Polynomial.natDegree_prod_of_monic S (fun P => P) (fun P hP => hUmonic P (hSs hP))
  have hb_eq : ∀ j, b j = ∑ S ∈ U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree = j), g S := by
    intro j
    unfold b smoothCoeff
    refine Finset.sum_congr ?_ fun S _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, U]
    constructor
    · rintro ⟨hS, hdeg⟩
      exact ⟨hS, (hdegS S (Finset.mem_powerset.mpr hS)).trans hdeg⟩
    · rintro ⟨hS, hdeg⟩
      exact ⟨hS, (hdegS S (Finset.mem_powerset.mpr hS)).symm.trans hdeg⟩
  have hsplit_le : ∀ n : ℕ,
      U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree ≤ n)
        = (Finset.range (n + 1)).biUnion
            (fun j => U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree = j)) := by
    intro n
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hS, hle⟩
      exact ⟨(∏ P ∈ S, P).natDegree, by omega, hS, rfl⟩
    · rintro ⟨j, hj, hS, hdeg⟩
      exact ⟨hS, by omega⟩
  have hsum_split : ∀ n : ℕ,
      (∑ S ∈ U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree ≤ n), g S)
        = ∑ j ∈ Finset.range (n + 1), b j := by
    intro n
    rw [hsplit_le n, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => (hb_eq j).symm
    · intro i _ j _ hij
      change Disjoint (U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree = i))
        (U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree = j))
      rw [Finset.disjoint_left]
      intro S hSi hSj
      exact hij ((Finset.mem_filter.mp hSi).2.symm.trans (Finset.mem_filter.mp hSj).2)
  -- the pointwise identification of one subset contribution
  have hpt : ∀ S ∈ U.powerset,
      (1 / (2 : ℝ) ^ d₁) *
        ((∏ _P ∈ S, (-(1 - c))) * ((dvdFinset d₁ (∏ P ∈ S, P)).card : ℝ))
        = g S * (if (∏ P ∈ S, P).natDegree ≤ d₁ then 1 else 0) := by
    intro S hS
    have hSs : S ⊆ U := Finset.mem_powerset.mp hS
    have hDmonic : (∏ P ∈ S, P).Monic :=
      monic_prod_of_primes S (fun P => P) (fun P hP => hUprime P (hSs hP))
    rw [card_monicDeg_dvd d₁ (∏ P ∈ S, P) hDmonic]
    have hprod : g S = (∏ _P ∈ S, (-(1 - c))) * ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) :=
      Finset.prod_mul_distrib
    have hprod2 : (∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)))
        = (2 : ℝ) ^ (-((∏ P ∈ S, P).natDegree : ℝ)) := by
      rw [hdegS S hS, Nat.cast_sum, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Finset.sum_neg_distrib, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    by_cases hle : (∏ P ∈ S, P).natDegree ≤ d₁
    · simp only [hle, ↓reduceIte, mul_one]
      rw [hprod, hprod2]
      push_cast
      have hpos : (0 : ℝ) < 2 := by norm_num
      have h1 : ((d₁ - (∏ P ∈ S, P).natDegree : ℕ) : ℝ)
          = (d₁ : ℝ) - ((∏ P ∈ S, P).natDegree : ℝ) := Nat.cast_sub hle
      calc (1 / (2 : ℝ) ^ d₁) * ((∏ _P ∈ S, (-(1 - c))) *
              (2 : ℝ) ^ (d₁ - (∏ P ∈ S, P).natDegree))
          = (∏ _P ∈ S, (-(1 - c))) *
              ((2 : ℝ) ^ ((d₁ - (∏ P ∈ S, P).natDegree : ℕ) : ℝ) / (2 : ℝ) ^ ((d₁ : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast, Real.rpow_natCast]
            ring
        _ = (∏ _P ∈ S, (-(1 - c))) * (2 : ℝ) ^ (-((∏ P ∈ S, P).natDegree : ℝ)) := by
            rw [← Real.rpow_sub hpos, h1]
            congr 2
            ring
    · simp only [hle, ↓reduceIte, mul_zero, Nat.cast_zero, mul_zero]
  -- the averaging identity
  have hE : (1 / (2 : ℝ) ^ d₁) *
      ∑ M : Char2Chowla.Part16.MonicDeg d₁, c ^ (omegaSmoothGood y h₀ M.1)
      = ∑ j ∈ Finset.range (d₁ + 1), b j := by
    have h1 : (∑ M : Char2Chowla.Part16.MonicDeg d₁, c ^ (omegaSmoothGood y h₀ M.1))
        = ∑ M : Char2Chowla.Part16.MonicDeg d₁, ∑ S ∈ U.powerset,
            (if (∏ P ∈ S, P) ∣ M.1 then ∏ _P ∈ S, (-(1 - c)) else 0) := by
      refine Finset.sum_congr rfl fun M _ => omegaSmoothGood_pow_eq_sum y h₀ M.1 c
    have h2 : (∑ M : Char2Chowla.Part16.MonicDeg d₁, ∑ S ∈ U.powerset,
            (if (∏ P ∈ S, P) ∣ M.1 then ∏ _P ∈ S, (-(1 - c)) else 0))
        = ∑ S ∈ U.powerset, (∏ _P ∈ S, (-(1 - c))) *
            ((dvdFinset d₁ (∏ P ∈ S, P)).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have h3 : (∑ M : Char2Chowla.Part16.MonicDeg d₁,
              (if (∏ P ∈ S, P) ∣ M.1 then ∏ _P ∈ S, (-(1 - c)) else 0))
          = ∑ _M ∈ dvdFinset d₁ (∏ P ∈ S, P), ∏ _P ∈ S, (-(1 - c)) := by
        unfold dvdFinset
        rw [Finset.sum_filter]
      rw [h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h3 : (1 / (2 : ℝ) ^ d₁) * ∑ S ∈ U.powerset, (∏ _P ∈ S, (-(1 - c))) *
            ((dvdFinset d₁ (∏ P ∈ S, P)).card : ℝ)
        = ∑ S ∈ U.powerset, g S * (if (∏ P ∈ S, P).natDegree ≤ d₁ then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => hpt S hS
    have h4 : (∑ S ∈ U.powerset, g S * (if (∏ P ∈ S, P).natDegree ≤ d₁ then 1 else 0))
        = ∑ S ∈ U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree ≤ d₁), g S := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [h1, h2, h3, h4, hsum_split d₁]
  -- the hypotheses of `Part14.smooth_factor_average_bound`
  have hIc : ∀ j, 1 ≤ j → j ≤ y →
      (((smoothPrimes y).filter (fun P => P.natDegree = j)).card : ℝ) = (I2 j : ℝ) := by
    intro j hj1 hjy
    have hset : (smoothPrimes y).filter (fun P => P.natDegree = j) = monicIrredFinset j := by
      ext P
      simp only [Finset.mem_filter, mem_smoothPrimes, mem_monicIrredFinset]
      constructor
      · rintro ⟨⟨hirr, _⟩, hdeg⟩
        exact ⟨hirr, hdeg⟩
      · rintro ⟨hirr, hdeg⟩
        exact ⟨⟨hirr, hdeg ▸ hjy⟩, hdeg⟩
    rw [hset]
    rfl
  have hIlo : ∀ j, 1 ≤ j → j ≤ y →
      (2 : ℝ) ^ (j : ℝ) - 2 * (2 : ℝ) ^ ((j : ℝ) / 2) ≤ (j : ℝ) * (I2 j : ℝ) :=
    fun j hj1 _ => I2_lower_bound hj1
  have hIup : ∀ j, 1 ≤ j → j ≤ y → (j : ℝ) * (I2 j : ℝ) ≤ (2 : ℝ) ^ (j : ℝ) :=
    fun j hj1 _ => I2_upper_bound hj1
  have hdeg1 : ∀ P ∈ smoothPrimes y, 1 ≤ P.natDegree := fun P hP => by
    have h := Irreducible.natDegree_pos (mem_smoothPrimes.mp hP).1
    omega
  have hdegy : ∀ P ∈ smoothPrimes y, P.natDegree ≤ y := fun P hP =>
    (mem_smoothPrimes.mp hP).2
  have hbad : badPrimes y h₀ ⊆ smoothPrimes y := Finset.filter_subset _ _
  have hbadsum : (∑ P ∈ badPrimes y h₀, (2 : ℝ) ^ (-(P.natDegree : ℝ)))
      ≤ (h₀.natDegree : ℝ) := by
    have hpt2 : ∀ P ∈ badPrimes y h₀,
        (2 : ℝ) ^ (-(P.natDegree : ℝ)) ≤ (P.natDegree : ℝ) := by
      intro P hP
      have hd1 : 1 ≤ P.natDegree := by
        have := Irreducible.natDegree_pos (mem_smoothPrimes.mp (Finset.mem_filter.mp hP).1).1
        omega
      have hnn : (2 : ℝ) ^ (-(P.natDegree : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hd1' : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hd1
      linarith
    have h1 : (∑ P ∈ badPrimes y h₀, (2 : ℝ) ^ (-(P.natDegree : ℝ)))
        ≤ ∑ P ∈ badPrimes y h₀, (P.natDegree : ℝ) := Finset.sum_le_sum hpt2
    have h2 : (∑ P ∈ badPrimes y h₀, (P.natDegree : ℝ))
        = ((∏ P ∈ badPrimes y h₀, P).natDegree : ℝ) := by
      rw [Polynomial.natDegree_prod_of_monic (badPrimes y h₀) (fun P => P) (fun P hP =>
        monic_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1)]
      push_cast
      rfl
    have hdvd : (∏ P ∈ badPrimes y h₀, P) ∣ h₀ := by
      rw [prod_primes_dvd_iff (badPrimes y h₀) (fun P hP =>
        prime_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1) h₀]
      intro P hP
      exact (Finset.mem_filter.mp hP).2
    have h3 : (∏ P ∈ badPrimes y h₀, P).natDegree ≤ h₀.natDegree := by
      obtain ⟨R, hR⟩ := hdvd
      have hR0 : R ≠ 0 := by
        intro h0'
        rw [h0', mul_zero] at hR
        exact hh₀ hR
      conv_rhs => rw [hR]
      rw [natDegree_mul
        (monic_prod_of_primes (badPrimes y h₀) (fun P => P) (fun P hP =>
          prime_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1)).ne_zero hR0]
      omega
    rw [h2] at h1
    exact le_trans h1 (by exact_mod_cast h3)
  have hdom : ∀ j, |b j| ≤
      ∑ S ∈ (smoothPrimes y).powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j),
        ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
    intro j
    have hsub : U.powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j) ⊆
        (smoothPrimes y).powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j) := by
      intro S hS
      obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.powerset_mono.mpr hUsub hS1, hS2⟩
    have hb_eq' : b j = ∑ S ∈ U.powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j), g S := by
      rw [hb_eq j]
      refine Finset.sum_congr ?_ fun S _ => rfl
      ext S
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hS, hdeg⟩
        exact ⟨hS, (hdegS S hS).symm.trans hdeg⟩
      · rintro ⟨hS, hdeg⟩
        exact ⟨hS, (hdegS S hS).trans hdeg⟩
    calc |b j|
        = |∑ S ∈ U.powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j), g S| := by
          rw [← hb_eq']
      _ ≤ ∑ S ∈ U.powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j), |g S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ U.powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j),
            ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hfac : ∀ P ∈ S, |(-(1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ)))| =
              (1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
            intro P _
            rw [abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_nonneg (by positivity)]
          have hle : ∀ P ∈ S, (1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ)) ≤
              (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
            intro P _
            have hle1 : (1 - c) ≤ 1 := by linarith
            have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by positivity
            nlinarith
          show |g S| ≤ ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ))
          rw [Finset.abs_prod, Finset.prod_congr rfl hfac]
          exact Finset.prod_le_prod₀ (fun P _ => by positivity) hle
      _ ≤ ∑ S ∈ (smoothPrimes y).powerset.filter (fun S => ∑ P ∈ S, P.natDegree = j),
            ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun S _ _ => Finset.prod_nonneg fun P _ => by positivity)
  have hB : (∑ j ∈ Finset.range (N + 1), b j)
      = ∏ P ∈ U, (1 - (1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ))) := by
    have hN : ∀ S ∈ U.powerset, (∏ P ∈ S, P).natDegree ≤ N := by
      intro S hS
      have hSs : S ⊆ U := Finset.mem_powerset.mp hS
      rw [hdegS S hS]
      have hle : (∑ P ∈ S, P.natDegree) ≤ ∑ P ∈ U, P.natDegree :=
        Finset.sum_le_sum_of_subset_of_nonneg hSs (fun _ _ _ => Nat.zero_le _)
      have hle2 : (∑ P ∈ U, P.natDegree) ≤ ∑ P ∈ smoothPrimes y, P.natDegree :=
        Finset.sum_le_sum_of_subset_of_nonneg hUsub (fun _ _ _ => Nat.zero_le _)
      have hmax : (∑ P ∈ smoothPrimes y, P.natDegree) ≤ N := le_max_right _ _
      omega
    have h2 : (∑ S ∈ U.powerset.filter (fun S => (∏ P ∈ S, P).natDegree ≤ N), g S)
        = ∑ S ∈ U.powerset, g S := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hle := hN S hS
      simp only [hle, ↓reduceIte]
    rw [← hsum_split N, h2]
    show (∑ S ∈ U.powerset, ∏ P ∈ S, (-(1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ))))
        = ∏ P ∈ U, (1 - (1 - c) * (2 : ℝ) ^ (-(P.natDegree : ℝ)))
    rw [← Finset.prod_one_add U]
    refine Finset.prod_congr rfl fun P _ => by ring
  have hd₁ : d₁ ≤ N := le_max_left _ _
  have hmain := Char2Chowla.Part14.smooth_factor_average_bound (smoothPrimes y)
    (badPrimes y h₀) (fun P => P.natDegree) (q := (2 : ℝ)) (by norm_num)
    hc0 hc1 hy hα0 hα1 I2 h₀.natDegree b N d₁ hd₁ hbad hdeg1 hdegy hIc hIlo hIup hbadsum hdom hB
  rw [hE]
  exact hmain

end Char2Chowla.Part17a
