import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Part 5: The polynomial `𝔽₂[X]` bridge

This module is the *polynomial* `ZMod 2` bridge that sits underneath the characteristic-2
Chowla-collapse blueprint.  It is deliberately self-contained: it imports only `Mathlib`
modules and none of `Char2Chowla.Part1`–`Part4`, so it can be compiled on its own.

It supplies five independent pieces.

1. **Polynomial Möbius on `(ZMod 2)[X]`.**  `muZMod2` is `UniqueFactorizationMonoid.moebius`
   specialized to `(ZMod 2)[X]`; we record squarefree / non-squarefree / irreducible /
   coprime-multiplicativity evaluations.

2. **Enumeration of `M_n(𝔽₂)`.**  Mathlib has no `Fintype` instance on
   `{p : R[X] // p.Monic ∧ p.natDegree = n}`.  We build one from
   `Polynomial.degreeLTEquiv` / `Polynomial.monicEquivDegreeLT` and derive
   `|M_n(𝔽₂)| = 2^n`, hence the "even split box" cardinality `2^n · 2^n = 2^{2n}`.

3. **Full Frobenius splitting over `(ZMod 2)[X]`.**  Existence *and* uniqueness of
   `F = F₀² + X · F₁²`, with `F₀ = split0 F`, `F₁ = split1 F` the even/odd coefficient
   extractions.  This is the `q = 2` replacement for the perfect-field `p`-th-root
   extraction used at odd `q`.

4. **Characteristic-2 `c = 0` partial-fraction degree strengthening.**  In characteristic 2
   the derivative kills every odd-index coefficient, so the derivative of a degree-`2s`
   polynomial has degree `≤ 2s - 2`; applied to the cleared partial-fraction denominator
   `∏_j (X + h_j)` this is the `2s - 2` strengthening used in the `c = 0` branch.

5. **Audit guards.**  The signed Witt–Hensel `∞`-phase congruence (M1 guard), the dual-term
   exponent comparison `K ≤ m/3` (C1 guard), and the even-degree monic correspondence
   (`deg F = 2m`), the odd-branch degree-`2m+1` guard (concluding `natDegree = 2m + 1` without
   asserting monicity), and the `1 ≤ k ≤ d - deg h₀` window (C2 guard).

Every declaration in this file depends only on `propext`, `Classical.choice` and
`Quot.sound`.
-/

open Polynomial Finset

namespace Char2Chowla.Part5

/-! ## 1. Polynomial Möbius on `(ZMod 2)[X]` -/

/-- The Möbius function on the unique factorization monoid `(ZMod 2)[X]`. -/
noncomputable abbrev muZMod2 : (ZMod 2)[X] → ℤ :=
  @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _

/-- On a squarefree polynomial the Möbius function is `(-1)` to the number of prime factors. -/
theorem mu_eq_pow_factors (F : (ZMod 2)[X]) (hF : Squarefree F) :
    muZMod2 F = (-1) ^ (UniqueFactorizationMonoid.factors F).card := by
  unfold muZMod2
  exact hF.moebius_eq

/-- A non-squarefree polynomial has Möbius value `0`. -/
theorem mu_of_not_squarefree (F : (ZMod 2)[X]) (hF : ¬ Squarefree F) :
    muZMod2 F = 0 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_of_not_squarefree hF

/-- An irreducible polynomial has Möbius value `-1`. -/
theorem mu_irreducible (F : (ZMod 2)[X]) (hF : Irreducible F) :
    muZMod2 F = -1 := by
  unfold muZMod2
  exact hF.moebius_eq

/-- The polynomial Möbius function is multiplicative on coprime pairs. -/
theorem mu_mul_coprime (F G : (ZMod 2)[X]) (h : IsRelPrime F G) :
    muZMod2 (F * G) = muZMod2 F * muZMod2 G := by
  unfold muZMod2
  exact h.moebius_mul

/-- `muZMod2 1 = 1`. -/
theorem mu_one : muZMod2 1 = 1 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_one

/-! ## 2. `M_n(𝔽₂)` enumeration -/

noncomputable instance instFintypeDegreeLT (n : ℕ) :
    Fintype (Polynomial.degreeLT (ZMod 2) n) :=
  Fintype.ofEquiv (Fin n → ZMod 2) (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv.symm

/-- The monic-degree-`n` equivalence, with `R := ZMod 2` fixed explicitly. -/
noncomputable abbrev monicEquiv (n : ℕ) :
    {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} ≃ Polynomial.degreeLT (ZMod 2) n :=
  @Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n

noncomputable instance instFintypeMonicDeg (n : ℕ) :
    Fintype {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} :=
  Fintype.ofEquiv (Polynomial.degreeLT (ZMod 2) n) (monicEquiv n).symm

/-- There are exactly `2^n` monic polynomials of degree `n` over `𝔽₂`. -/
theorem card_monic_deg_zmod2 (n : ℕ) :
    Fintype.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n} = 2 ^ n := by
  rw [Fintype.card_congr (monicEquiv n),
      Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- The "even split box" `M_m(𝔽₂) × {polynomials of degree `< m}` has `2^{2m}` elements. -/
theorem card_even_split_box (m : ℕ) :
    Fintype.card {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = m} *
    Fintype.card (Polynomial.degreeLT (ZMod 2) m) = 2 ^ (2 * m) := by
  have hdeg : Fintype.card (Polynomial.degreeLT (ZMod 2) m) = 2 ^ m := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) m).toEquiv,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [card_monic_deg_zmod2, hdeg, ← pow_add, two_mul]

/-! ## 3. Full Frobenius splitting over `(ZMod 2)[X]` -/

/-- Even-index coefficient extraction: `split0 F = ∑_i F_{2i} X^i`. -/
noncomputable def split0 (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))

/-- Odd-index coefficient extraction: `split1 F = ∑_i F_{2i+1} X^i`. -/
noncomputable def split1 (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))

/-- Over `ZMod 2` every element is its own square. -/
theorem zmod2_sq : ∀ c : ZMod 2, c ^ 2 = c := by decide

/-- `Polynomial.expand` over `ZMod 2` is injective; this is the engine of the uniqueness of
the `F = F₀² + X·F₁²` decomposition. -/
theorem expand_two_injective : Function.Injective (Polynomial.expand (ZMod 2) 2) :=
  Polynomial.expand_injective (by decide)

/-- `2 = 0` in `(ZMod 2)[X]`. -/
private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h : ((2 : ℕ) : (ZMod 2)[X]) = 0 := by
    rw [← C_eq_natCast, CharP.cast_eq_zero (ZMod 2) 2, map_zero]
  simpa using h

/-- In characteristic 2, `(p + q)² = p² + q²` in `(ZMod 2)[X]`. -/
private lemma char2_add_sq_poly (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  calc
    (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, add_zero]

/-- In `(ZMod 2)[X]`, squaring agrees with the `2`-fold Frobenius `Polynomial.expand`. -/
private lemma sq_eq_expand_two (g : (ZMod 2)[X]) :
    g ^ 2 = Polynomial.expand (ZMod 2) 2 g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [char2_add_sq_poly, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.expand_monomial]
    have hm : (monomial n a : (ZMod 2)[X]) ^ 2 = monomial (2 * n) (a ^ 2) := by
      have h1 : (monomial n a : (ZMod 2)[X]) = C a * X ^ n := (C_mul_X_pow_eq_monomial).symm
      have h2 : (monomial (2 * n) (a ^ 2) : (ZMod 2)[X]) = C (a ^ 2) * X ^ (2 * n) :=
        (C_mul_X_pow_eq_monomial).symm
      rw [h1, h2, mul_pow, ← C_pow, ← pow_mul, mul_comm n 2]
    rw [hm, zmod2_sq, mul_comm]

/-- Coefficients of a `Finset` sum of polynomials. -/
private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  let φ : (ZMod 2)[X] →+ ZMod 2 :=
    { toFun := fun p => p.coeff n
      map_zero' := by simp
      map_add' := fun p q => by simp }
  exact map_sum φ f s

/-- `(split0 F).coeff j = F.coeff (2 * j)`. -/
private lemma coeff_split0 (F : (ZMod 2)[X]) (j : ℕ) :
    (split0 F).coeff j = F.coeff (2 * j) := by
  unfold split0
  rw [coeff_finset_sum]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

/-- `(split1 F).coeff j = F.coeff (2 * j + 1)`. -/
private lemma coeff_split1 (F : (ZMod 2)[X]) (j : ℕ) :
    (split1 F).coeff j = F.coeff (2 * j + 1) := by
  unfold split1
  rw [coeff_finset_sum]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

/-- **Frobenius splitting, existence.**  Every `F ∈ (ZMod 2)[X]` is uniquely of the form
`F₀² + X · F₁²`; here we exhibit `F₀ = split0 F`, `F₁ = split1 F`. -/
theorem frobenius_split_exists (F : (ZMod 2)[X]) :
    F = (split0 F) ^ 2 + Polynomial.X * (split1 F) ^ 2 := by
  ext n
  rw [coeff_add, sq_eq_expand_two (split0 F), sq_eq_expand_two (split1 F)]
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hn : j + j = 2 * j := by ring
    rw [hn, coeff_expand_mul' (by decide : 0 < 2), coeff_split0]
    cases j with
    | zero => simp
    | succ k =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2, coeff_X_mul, coeff_expand (by decide : 0 < 2)]
      have hodd : ¬ (2 ∣ 2 * k + 1) := by rintro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd, add_zero]
  · rw [coeff_expand (by decide : 0 < 2)]
    have hodd : ¬ (2 ∣ 2 * j + 1) := by rintro ⟨t, ht⟩; omega
    rw [ite_eq_right hodd, zero_add, coeff_X_mul, coeff_expand_mul' (by decide : 0 < 2),
      coeff_split1]

/-- In `ZMod 2`, `y + y = 0`. -/
private lemma zmod2_add_self (y : ZMod 2) : y + y = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]

/-- In `ZMod 2`, `x + y = 0` forces `x = y`. -/
private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc
    x = x + 0 := (add_zero x).symm
    _ = x + (y + y) := by rw [zmod2_add_self y]
    _ = (x + y) + y := by rw [add_assoc]
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

/-- In `(ZMod 2)[X]`, `p + q = 0` forces `p = q`. -/
private lemma poly_eq_of_add_eq_zero {p q : (ZMod 2)[X]} (h : p + q = 0) : p = q := by
  ext n
  have hn : p.coeff n + q.coeff n = 0 := by
    have := congrArg (fun t : (ZMod 2)[X] => t.coeff n) h
    simpa [coeff_add] using this
  exact zmod2_eq_of_add_eq_zero hn

set_option linter.unusedVariables false in
/-- **Frobenius splitting, uniqueness.**  The representation `F = A² + X · B²` is unique. -/
theorem frobenius_split_unique {F A B A' B' : (ZMod 2)[X]}
    (h : A ^ 2 + Polynomial.X * B ^ 2 = A' ^ 2 + Polynomial.X * B' ^ 2) :
    A = A' ∧ B = B' := by
  have hz : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  have hsum : (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2) = 0 := by
    calc
      (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2)
          = (A ^ 2 + X * B ^ 2) + (A' ^ 2 + X * B' ^ 2) := by ring
      _ = (A' ^ 2 + X * B' ^ 2) + (A' ^ 2 + X * B' ^ 2) := by rw [h]
      _ = 2 * (A' ^ 2 + X * B' ^ 2) := by ring
      _ = 0 := by rw [hz, zero_mul]
  have hsq : (A + A') ^ 2 = X * (B + B') ^ 2 := by
    rw [char2_add_sq_poly, char2_add_sq_poly]
    calc
      A ^ 2 + A' ^ 2
          = (A ^ 2 + A' ^ 2) + 2 * (X * (B ^ 2 + B' ^ 2)) := by rw [hz, zero_mul, add_zero]
      _ = (A ^ 2 + A' ^ 2) + X * (B ^ 2 + B' ^ 2) + X * (B ^ 2 + B' ^ 2) := by ring
      _ = 0 + X * (B ^ 2 + B' ^ 2) := by rw [hsum, zero_add]
      _ = X * (B ^ 2 + B' ^ 2) := zero_add _
  have hA : A + A' = 0 := by
    ext j
    have hkey : ((A + A') ^ 2).coeff (2 * j) = (X * (B + B') ^ 2).coeff (2 * j) := by
      rw [hsq]
    rw [sq_eq_expand_two, coeff_expand_mul' (by decide : 0 < 2)] at hkey
    rw [coeff_zero]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero] at hkey
      exact hkey
    | succ k =>
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2, coeff_X_mul, sq_eq_expand_two, coeff_expand (by decide : 0 < 2)] at hkey
      have hodd : ¬ (2 ∣ 2 * k + 1) := by rintro ⟨t, ht⟩; omega
      rw [ite_eq_right hodd] at hkey
      exact hkey
  have hB : B + B' = 0 := by
    have h0 : (A + A') ^ 2 = 0 := by rw [hA, zero_pow (by decide)]
    have hX0 : X * (B + B') ^ 2 = 0 := by rw [← hsq, h0]
    have hsq0 : (B + B') ^ 2 = 0 := by
      ext n
      rw [coeff_zero]
      have hn := congrArg (fun t : (ZMod 2)[X] => t.coeff (n + 1)) hX0
      rw [coeff_zero, coeff_X_mul] at hn
      exact hn
    have hexp : Polynomial.expand (ZMod 2) 2 (B + B') = Polynomial.expand (ZMod 2) 2 0 := by
      rw [map_zero, ← sq_eq_expand_two, hsq0]
    exact expand_two_injective hexp
  exact ⟨poly_eq_of_add_eq_zero hA, poly_eq_of_add_eq_zero hB⟩

/-- **Frobenius splitting, existence and uniqueness.** -/
theorem frobenius_split_exists_unique (F : (ZMod 2)[X]) :
    ∃! p : (ZMod 2)[X] × (ZMod 2)[X], F = (p.1) ^ 2 + Polynomial.X * (p.2) ^ 2 := by
  refine ⟨(split0 F, split1 F), frobenius_split_exists F, ?_⟩
  rintro ⟨A, B⟩ hAB
  have hAB' : (split0 F) ^ 2 + Polynomial.X * (split1 F) ^ 2 = A ^ 2 + Polynomial.X * B ^ 2 :=
    (frobenius_split_exists F).symm.trans hAB
  have huniq := frobenius_split_unique (F := F) hAB'
  exact Prod.ext huniq.1.symm huniq.2.symm

/-! ## 4. Characteristic-2 `c = 0` partial-fraction degree strengthening -/

/-- In characteristic 2 the derivative kills every coefficient of odd index. -/
theorem char2_derivative_coeff_eq_zero_of_odd (G : (ZMod 2)[X]) (n : ℕ) (hn : Odd n) :
    (Polynomial.derivative G).coeff n = 0 := by
  rw [coeff_derivative]
  have h1 : (↑n + 1 : ZMod 2) = 0 := by
    rcases hn with ⟨k, hk⟩
    have hk2 : n + 1 = 2 * (k + 1) := by omega
    have hcast : (↑n + 1 : ZMod 2) = ((n + 1 : ℕ) : ZMod 2) := by push_cast; rfl
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hcast, hk2, Nat.cast_mul, h2, zero_mul]
  rw [h1, mul_zero]

/-- The derivative of a degree-`≤ 2s` polynomial over `𝔽₂` has degree `≤ 2s - 2`. -/
theorem char2_derivative_natDegree_le_2s_sub_2 (G : (ZMod 2)[X]) (s : ℕ) (hs : 1 ≤ s)
    (hG : G.natDegree ≤ 2 * s) :
    (Polynomial.derivative G).natDegree ≤ 2 * s - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [coeff_derivative]
    have hgt : G.natDegree < n + 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  · exact char2_derivative_coeff_eq_zero_of_odd G n ⟨k, hk⟩

/-- The `2s - 2` strengthening for the cleared partial-fraction denominator `∏_j (X + h_j)`.

Note: the hypothesis `∀ j, (h j).natDegree ≤ 1` is necessary — for an arbitrary family
`h : Fin (2s) → (ZMod 2)[X]` the product `∏_j (X + h j)` has unbounded degree and the
claimed bound is false (e.g. `s = 1`, `h 0 = X^3` gives derivative `1 + X^2` of degree 2).
In the intended application `h j` is constant (a root of the denominator), so the hypothesis
is automatic. -/
theorem char2_pf_cleared_natDegree_le_2s_sub_2 (s : ℕ) (hs : 1 ≤ s)
    (h : Fin (2 * s) → (ZMod 2)[X]) (hh : ∀ j, (h j).natDegree ≤ 1) :
    (Polynomial.derivative (∏ j : Fin (2 * s), (Polynomial.X + h j))).natDegree ≤ 2 * s - 2 := by
  apply char2_derivative_natDegree_le_2s_sub_2 _ s hs
  calc
    (∏ j : Fin (2 * s), (X + h j)).natDegree
        ≤ ∑ j : Fin (2 * s), (X + h j).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _j : Fin (2 * s), 1 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        calc
          (X + h j).natDegree ≤ max X.natDegree (h j).natDegree := natDegree_add_le _ _
          _ = max 1 (h j).natDegree := by rw [natDegree_X]
          _ ≤ 1 := max_le le_rfl (hh j)
    _ = 2 * s := by simp

/-- The cleared partial-fraction numerator is exactly the derivative of the denominator.

Note: the hypothesis `∀ j, derivative (h j) = 0` is necessary — otherwise
`derivative (X + h j) = 1 + (h j)' ≠ 1`.  It is automatic when `h j` is constant. -/
theorem char2_pf_numerator_eq_derivative (s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (hh : ∀ j, Polynomial.derivative (h j) = 0) :
    Polynomial.derivative (∏ j : Fin (2 * s), (Polynomial.X + h j)) =
      ∑ j : Fin (2 * s), ∏ i ∈ Finset.univ.erase j, (Polynomial.X + h i) := by
  rw [Polynomial.derivative_prod_finset]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [derivative_add, derivative_X, hh j, add_zero, mul_one]

/-! ## 5. Signed Witt–Hensel `∞`-phase congruence (M1 guard) -/

/-- The signed `∞`-phase factor `(-1)^m (1 + 2m)` is identically `1` in `ZMod 4`. -/
theorem witt_inf_phase_signed_eq_one (m : ℕ) :
    (-1 : ZMod 4) ^ m * (1 + 2 * (m : ZMod 4)) = 1 := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hm : k + k = 2 * k := by ring
    rw [hm, pow_mul]
    have h1 : (-1 : ZMod 4) ^ 2 = 1 := by decide
    rw [h1, one_pow, one_mul]
    push_cast
    have hkey : (1 + 2 * (2 * (k : ZMod 4)) : ZMod 4) - 1 = (4 : ZMod 4) * (k : ZMod 4) := by
      ring
    rw [h4, zero_mul] at hkey
    exact sub_eq_zero.mp hkey
  · rw [pow_add, pow_mul, pow_one]
    have h1 : (-1 : ZMod 4) ^ 2 = 1 := by decide
    rw [h1, one_pow, one_mul]
    push_cast
    have hkey : (-1 : ZMod 4) * (1 + 2 * (2 * (k : ZMod 4) + 1)) - 1 =
        -(4 : ZMod 4) * (1 + (k : ZMod 4)) := by ring
    rw [h4, neg_zero, zero_mul] at hkey
    exact sub_eq_zero.mp hkey

/-- The unsigned `∞`-phase factor `1 + 2m` is *not* `1` for odd `m`: the sign in the
signed version is essential. -/
theorem witt_inf_phase_unsigned_ne_one_of_odd (m : ℕ) (hm : Odd m) :
    (1 + 2 * (m : ZMod 4)) ≠ 1 := by
  rcases hm with ⟨k, rfl⟩
  intro h
  have h4 : (4 : ZMod 4) = 0 := by decide
  push_cast at h
  have hkey : (1 + 2 * (2 * (k : ZMod 4) + 1) : ZMod 4) - 1 =
      2 + (4 : ZMod 4) * (k : ZMod 4) := by ring
  rw [h4, zero_mul, add_zero] at hkey
  have h2 : (2 : ZMod 4) = 0 := by
    calc
      (2 : ZMod 4) = (1 + 2 * (2 * (k : ZMod 4) + 1) : ZMod 4) - 1 := by
        rw [hkey]
      _ = 0 := by rw [h]; ring
  exact absurd h2 (by decide)

/-! ## 6. C1 guard — dual-term exponent comparison -/

/-- If `3K ≤ m` then the two-term exponent budget `2K ≤ m - K` holds. -/
theorem c1_exponent_comparison (m K : ℕ) (hK : 3 * K ≤ m) : 2 * K ≤ m - K := by
  omega

/-- For `q ≥ 2` the dual-term power `q^{2K}` is dominated by `q^{m-K}`. -/
theorem c1_two_term_exponent_domination (q m K : ℕ) (hq : 2 ≤ q) (hK : 3 * K ≤ m) :
    q ^ (2 * K) ≤ q ^ (m - K) :=
  pow_le_pow_right' (by omega : 1 ≤ q) (c1_exponent_comparison m K hK)

/-! ## 7. C2 guard — monic degree `2m` / `2m+1` correspondence and the window -/

/-- A Frobenius split with `F₀` monic of degree `m` and `F₁` of degree `< m` is monic of
degree `2m`. -/
theorem even_degree_split_monic (m : ℕ) (F0 F1 : (ZMod 2)[X])
    (hF0 : F0.Monic) (hF0deg : F0.natDegree = m) (hF1 : F1.natDegree < m) :
    (F0 ^ 2 + Polynomial.X * F1 ^ 2).Monic ∧
      (F0 ^ 2 + Polynomial.X * F1 ^ 2).natDegree = 2 * m := by
  have hsq_monic : (F0 ^ 2).Monic := hF0.pow 2
  have hsq_deg : (F0 ^ 2).natDegree = 2 * m := by
    rw [natDegree_pow, hF0deg]
  have hF1sq_deg : (F1 ^ 2).natDegree = 2 * F1.natDegree := natDegree_pow F1 2
  have hX_deg : (X * F1 ^ 2).natDegree < (F0 ^ 2).natDegree := by
    calc
      (X * F1 ^ 2).natDegree ≤ X.natDegree + (F1 ^ 2).natDegree := natDegree_mul_le
      _ = 1 + 2 * F1.natDegree := by rw [natDegree_X, hF1sq_deg]
      _ < 2 * m := by omega
      _ = (F0 ^ 2).natDegree := hsq_deg.symm
  refine ⟨?_, ?_⟩
  · exact Monic.add_of_left hsq_monic (degree_lt_degree hX_deg)
  · rw [natDegree_add_eq_left_of_natDegree_lt hX_deg, hsq_deg]

/-- A Frobenius split with `F₁` monic of degree `m` and `F₀` of degree `≤ m` has degree
`2m + 1`.  This odd guard certifies the **degree `2m + 1`** of the split polynomial only;
it does not assert the full odd Frobenius split (existence, uniqueness, monicity or
squarefreeness of `F₀² + X · F₁²`). -/
theorem odd_degree_split_monic (m : ℕ) (F0 F1 : (ZMod 2)[X])
    (hF1 : F1.Monic) (hF1deg : F1.natDegree = m) (hF0 : F0.natDegree ≤ m) :
    (F0 ^ 2 + Polynomial.X * F1 ^ 2).natDegree = 2 * m + 1 := by
  have hXmonic : (X * F1 ^ 2).Monic := monic_X.mul (hF1.pow 2)
  have hXdeg : (X * F1 ^ 2).natDegree = 1 + 2 * m := by
    rw [Monic.natDegree_mul monic_X (hF1.pow 2), natDegree_X, natDegree_pow, hF1deg]
  have hF0sq : (F0 ^ 2).natDegree < (X * F1 ^ 2).natDegree := by
    rw [natDegree_pow, hXdeg]
    omega
  rw [natDegree_add_eq_right_of_natDegree_lt hF0sq, hXdeg]
  ring

/-- The `1 ≤ k ≤ d - deg h₀` window forces `d < m` and `deg h₀ ≤ d - 1`. -/
theorem c2_even_branch_window (m d k hdeg : ℕ) (hd : d = m - k)
    (hk1 : 1 ≤ k) (hk2 : k ≤ d - hdeg) :
    1 ≤ k ∧ k ≤ d - hdeg ∧ d < m ∧ hdeg ≤ d - 1 := by
  omega

end Char2Chowla.Part5
