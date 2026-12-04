import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 11: Algebraic Euler trace, rational-function residues and the characteristic-2 collapse

This module is self-contained: it imports only `Mathlib` modules.

Contents.

1. `resInf` -- the residue at infinity of `N / A`, and `redPow A m` -- the reduced power
   `X^m mod A`.
2. `companionMat` -- the Frobenius companion matrix, its powers, and the trace formula
   `euler_trace_formula_companion`: for a monic `A` of degree `n ≥ 1`,
   `trace (aeval (companionMat A) P) = ((derivative A * P) %ₘ A).coeff (n - 1)`, i.e. the
   residue at infinity of `P · A' / A`.  The proof runs through the Newton-type triangular
   system satisfied by both sides (`sum_diagSum_eq`, `sum_derivTrace_eq`) and the shared
   recurrence (`diagSum_add`, `derivTrace_add`).
3. `resInf_add`, `resInf_smul`, `resInf_eq_zero_of_natDegree_add_two_le` -- `R`-linearity and
   the degree bound; `resInf_derivative_sq_eq_zero_char2` -- exact differentials `(U/V)'` have
   zero residue at infinity in characteristic 2; `local_residue_sum_partial_fraction` -- the
   partial-fraction identity identifying the residue at infinity with the sum of the local
   residues at the primes dividing the denominator.
4. `char2_deriv_frob_coset` -- the two coset Frobenius derivative identities of Theorem 3.1
   Step 3; `dvd_pow_derivative_cube_of_sq` -- the squarefull primes die;
   `char2_polar_cubic`, `char2_third_diff_cubic` -- the polarization of the cubic monomial in
   characteristic 2; and `coset_finite_place_quadratic_collapse_step3` -- the finite-place
   quadratic collapse: the cubic trace form has vanishing third discrete difference and the
   explicit polar alternating bilinear form `resInf (W (U V² + U² V)) F₁` of eq. (3.4).
-/

namespace Char2Chowla.Part11

open Polynomial Matrix



/-! ## 1. Basic definitions -/

/-- The residue at infinity of the rational function `N / A`: the coefficient of `X⁻¹` in the
Laurent expansion of `N / A` at infinity.  For a monic `A` of degree `n ≥ 1` this is the
coefficient of `X^(n-1)` in the remainder `N %ₘ A`. -/
noncomputable def resInf {R : Type*} [CommRing R] (N A : R[X]) : R :=
  if A.natDegree = 0 then 0 else (N %ₘ A).coeff (A.natDegree - 1)

/-- The `m`-th power of `X`, reduced modulo `A`. -/
noncomputable def redPow {R : Type*} [CommRing R] (A : R[X]) (m : ℕ) : R[X] :=
  X ^ m %ₘ A

/-! ## 2. Elementary facts about reduction modulo a monic polynomial -/

theorem coeff_finset_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (j : ℕ) : (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  simp only [← lcoeff_apply, map_sum]

theorem coeff_smul_eq {R : Type*} [CommRing R] (c : R) (p : R[X]) (j : ℕ) :
    (c • p).coeff j = c * p.coeff j := by
  simp only [← lcoeff_apply, map_smul, smul_eq_mul]

/-- A polynomial of positive degree forces the coefficient ring to be nontrivial. -/
theorem nontrivial_of_one_le_natDegree {R : Type*} [CommRing R] {A : R[X]}
    (h : 1 ≤ A.natDegree) : Nontrivial R := by
  by_contra h'
  rw [not_nontrivial_iff_subsingleton] at h'
  have hA : A = 0 := Subsingleton.elim _ _
  rw [hA] at h
  simp at h

theorem ne_zero_of_one_le_natDegree {R : Type*} [CommRing R] {A : R[X]}
    (h : 1 ≤ A.natDegree) : A ≠ 0 := by
  intro hA
  rw [hA] at h
  simp at h

theorem ne_one_of_one_le_natDegree {R : Type*} [CommRing R] {A : R[X]}
    (h : 1 ≤ A.natDegree) : A ≠ 1 := by
  intro hA
  rw [hA] at h
  simp at h

theorem modByMonic_eq_self_of_natDegree_lt {R : Type*} [CommRing R] {A p : R[X]}
    (hA : A.Monic) (h : p.natDegree < A.natDegree) : p %ₘ A = p := by
  have h1 : 1 ≤ A.natDegree := Nat.succ_le_of_lt (Nat.zero_lt_of_lt h)
  have hnt : Nontrivial R := nontrivial_of_one_le_natDegree h1
  have hA0 : A ≠ 0 := ne_zero_of_one_le_natDegree h1
  exact (@modByMonic_eq_self_iff R _ p A hnt hA).mpr <|
    calc degree p ≤ (p.natDegree : WithBot ℕ) := degree_le_natDegree
      _ < (A.natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr h
      _ = degree A := (degree_eq_natDegree hA0).symm

theorem redPow_eq_self {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {m : ℕ}
    (hm : m < A.natDegree) : redPow A m = X ^ m := by
  unfold redPow
  exact modByMonic_eq_self_of_natDegree_lt hA (Nat.lt_of_le_of_lt (natDegree_X_pow_le m) hm)

theorem coeff_redPow_of_lt {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {m j : ℕ}
    (hm : m < A.natDegree) (hj : m ≠ j) : (redPow A m).coeff j = 0 := by
  rw [redPow_eq_self hA hm, coeff_X_pow]
  exact ite_eq_right (Ne.symm hj)

theorem coeff_redPow_self {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {m : ℕ}
    (hm : m < A.natDegree) : (redPow A m).coeff m = 1 := by
  rw [redPow_eq_self hA hm, coeff_X_pow]
  exact ite_eq_left rfl

theorem natDegree_redPow_lt {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (m : ℕ) : (redPow A m).natDegree < A.natDegree :=
  natDegree_modByMonic_lt (X ^ m) hA (ne_one_of_one_le_natDegree h1)

/-- The reduction of `X^m` modulo a monic `A` of degree `n` satisfies the recurrence
`X^n ≡ -∑_{i<n} a_i X^i`. -/
theorem redPow_add {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {m : ℕ} (hm : n ≤ m) :
    redPow A m = - ∑ i ∈ Finset.range n, A.coeff i • redPow A (m - n + i) := by
  set S : R[X] := ∑ i ∈ Finset.range n, A.coeff i • X ^ (m - n + i)
  have hA_sum : A = X ^ n + ∑ i ∈ Finset.range n, A.coeff i • X ^ i := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow A]
    rw [Finset.sum_range_succ, hA.coeff_natDegree]
    simp only [← hn, smul_eq_C_mul, map_one, one_mul, add_comm]
  have hmul : X ^ m + S = X ^ (m - n) * A := by
    rw [hA_sum, mul_add, Finset.mul_sum]
    have hxn : (X : R[X]) ^ (m - n) * X ^ n = X ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hxn]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    calc A.coeff i • X ^ (m - n + i)
        = A.coeff i • (X ^ (m - n) * X ^ i) := by rw [pow_add]
      _ = X ^ (m - n) * (A.coeff i • X ^ i) := by rw [mul_smul_comm]
  have hdvd : A ∣ X ^ m - (-S) := by
    rw [sub_neg_eq_add]
    exact ⟨X ^ (m - n), by rw [hmul, mul_comm]⟩
  have hmod : X ^ m %ₘ A = (-S) %ₘ A := modByMonic_eq_of_dvd_sub hA hdvd
  have hS : S %ₘ A = ∑ i ∈ Finset.range n, A.coeff i • (X ^ (m - n + i) %ₘ A) := by
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, modByMonicHom_apply]
  have hneg : (-S) %ₘ A = -(S %ₘ A) := by
    rw [← modByMonicHom_apply, map_neg, modByMonicHom_apply]
  unfold redPow
  rw [hmod, hneg, hS]

/-- The `A`-coefficient recurrence for the reduced powers of `X`. -/
theorem sum_coeff_redPow_eq_zero {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {m : ℕ} (hm : n ≤ m) (j : ℕ) :
    ∑ v ∈ Finset.range (n + 1), A.coeff v * (redPow A (m - n + v)).coeff j = 0 := by
  have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
  rw [Finset.sum_range_succ, hcn, one_mul, Nat.sub_add_cancel hm]
  rw [redPow_add hA hn hm, coeff_neg, coeff_finset_sum]
  have h2 : (∑ i ∈ Finset.range n, (A.coeff i • redPow A (m - n + i)).coeff j) =
      ∑ i ∈ Finset.range n, A.coeff i * (redPow A (m - n + i)).coeff j :=
    Finset.sum_congr rfl fun i _ => coeff_smul_eq _ _ _
  rw [h2]
  ring


/-! ## 3. The companion matrix and its powers -/

/-- The Frobenius companion matrix of `A`: `1` on the subdiagonal, `-A.coeff i` in the last
column, `0` elsewhere.  It is the matrix of multiplication by `X` on `R[X]/(A)` in the basis
`1, X, …, X^(n-1)`. -/
def companionMat {R : Type*} [CommRing R] (A : R[X]) :
    Matrix (Fin A.natDegree) (Fin A.natDegree) R :=
  Matrix.of fun i j =>
    (if i.1 = j.1 + 1 then 1 else 0) - (if j.1 = A.natDegree - 1 then A.coeff i.1 else 0)

theorem companionMat_apply {R : Type*} [CommRing R] (A : R[X]) (i j : Fin A.natDegree) :
    companionMat A i j =
      (if i.1 = j.1 + 1 then 1 else 0) - (if j.1 = A.natDegree - 1 then A.coeff i.1 else 0) := rfl

/-- The standard `ite` form of the companion matrix. -/
theorem companionMat_apply_ite {R : Type*} [CommRing R] (A : R[X]) (i j : Fin A.natDegree) :
    companionMat A i j =
      if i.1 = j.1 + 1 then 1 else if j.1 = A.natDegree - 1 then -A.coeff i.1 else 0 := by
  rw [companionMat_apply]
  by_cases h1 : i.1 = j.1 + 1
  · have h2 : j.1 ≠ A.natDegree - 1 := by have := i.2; omega
    simp [h1, h2]
  · by_cases h2 : j.1 = A.natDegree - 1
    · have h1' : i.1 ≠ A.natDegree - 1 + 1 := by omega
      simp [h2, h1']
    · simp [h1, h2]

theorem sum_ite_subdiag {R : Type*} [AddCommMonoid R] {n : ℕ} (i : Fin n) (c : ℕ → R) :
    (∑ l : Fin n, if i.1 = l.1 + 1 then c l.1 else 0) = if i.1 = 0 then 0 else c (i.1 - 1) := by
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · have hiff : ∀ l : Fin n, (i.1 = l.1 + 1) ↔ l = ⟨i.1 - 1, by omega⟩ := fun l => by
      rw [Fin.ext_iff]
      change i.1 = l.1 + 1 ↔ l.1 = i.1 - 1
      omega
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp [hi0]

theorem sum_ite_last {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ} (hn : 1 ≤ n) (c : ℕ → R)
    (a : R) : (∑ l : Fin n, if l.1 = n - 1 then a * c l.1 else 0) = a * c (n - 1) := by
  have hiff : ∀ l : Fin n, (l.1 = n - 1) ↔ l = ⟨n - 1, by omega⟩ := fun l => by
    rw [Fin.ext_iff]
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  simp

/-- Multiplication by `X` on representatives of degree `< n` modulo a monic `A`. -/
theorem X_mul_modByMonic {R : Type*} [CommRing R] {A Q : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) (hQ : Q.natDegree < n) :
    (X * Q) %ₘ A = X * Q - C (Q.coeff (n - 1)) * A := by
  set r : R[X] := X * Q - C (Q.coeff (n - 1)) * A
  have hr : r.natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [r, coeff_sub, coeff_C_mul, coeff_X_mul]
    by_cases hmn : m' = n - 1
    · have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
      have hmn' : m' + 1 = n := by omega
      rw [hmn', hcn, hmn, mul_one, sub_self]
    · have h1 : Q.coeff m' = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : A.coeff (m' + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2, mul_zero, sub_zero]
  have hr0 : r %ₘ A = r := modByMonic_eq_self_of_natDegree_lt hA (by omega)
  have hCA : (C (Q.coeff (n - 1)) * A) %ₘ A = 0 := by
    rw [modByMonic_eq_zero_iff_dvd hA]
    exact ⟨C (Q.coeff (n - 1)), mul_comm _ _⟩
  have hsplit : X * Q = r + C (Q.coeff (n - 1)) * A := by simp [r]
  rw [hsplit, add_modByMonic, hr0, hCA, add_zero]

/-- The coefficient recurrence for the reduced powers of `X`. -/
theorem coeff_redPow_succ {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) (h1 : 1 ≤ n) (m : ℕ) {i : ℕ} (hi : i < n) :
    (redPow A (m + 1)).coeff i =
      (if i = 0 then 0 else (redPow A m).coeff (i - 1)) - A.coeff i * (redPow A m).coeff (n - 1) := by
  have hQ : (redPow A m).natDegree < n := by
    rw [← hn]; exact natDegree_redPow_lt hA (by omega) m
  have hdvd : A ∣ X ^ (m + 1) - X * redPow A m := by
    have hsub : X ^ m - redPow A m = A * (X ^ m /ₘ A) := by
      unfold redPow
      rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    refine ⟨X * (X ^ m /ₘ A), ?_⟩
    calc X ^ (m + 1) - X * redPow A m = X * (X ^ m - redPow A m) := by rw [pow_succ']; ring
      _ = X * (A * (X ^ m /ₘ A)) := by rw [hsub]
      _ = A * (X * (X ^ m /ₘ A)) := by ring
  have hred : redPow A (m + 1) = (X * redPow A m) %ₘ A :=
    modByMonic_eq_of_dvd_sub hA hdvd
  rw [hred, X_mul_modByMonic hA hn hQ, coeff_sub, coeff_C_mul]
  cases i with
  | zero => simp only [coeff_X_mul_zero, ite_true]; ring
  | succ i' => simp only [coeff_X_mul, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; ring

/-- The entries of the powers of the companion matrix. -/
theorem companionMat_pow_apply {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (k : ℕ) (i j : Fin A.natDegree) :
    (companionMat A ^ k) i j = (redPow A (k + j.1)).coeff i.1 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.zero_add, redPow_eq_self hA j.2, coeff_X_pow]
    by_cases h : i = j
    · subst h; simp
    · have h' : i.1 ≠ j.1 := fun h' => h (Fin.ext h')
      simp [h, h']
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hsum : (∑ l : Fin A.natDegree, companionMat A i l * (redPow A (k + j.1)).coeff l.1) =
        (if i.1 = 0 then 0 else (redPow A (k + j.1)).coeff (i.1 - 1)) -
          A.coeff i.1 * (redPow A (k + j.1)).coeff (A.natDegree - 1) := by
      simp only [companionMat, Matrix.of_apply]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [sum_ite_subdiag i (fun l => (redPow A (k + j.1)).coeff l),
        sum_ite_last h1 (fun l => (redPow A (k + j.1)).coeff l) (A.coeff i.1)]
    rw [hsum]
    have hsucc := coeff_redPow_succ hA rfl h1 (k + j.1) i.2
    have hkj : k + 1 + j.1 = k + j.1 + 1 := by omega
    rw [hkj]
    exact hsucc.symm

/-- The trace of the `k`-th power of the companion matrix is the diagonal sum of the reduced
powers. -/
theorem trace_companionMat_pow {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (k : ℕ) :
    Matrix.trace (companionMat A ^ k) =
      ∑ j ∈ Finset.range A.natDegree, (redPow A (k + j)).coeff j := by
  calc Matrix.trace (companionMat A ^ k)
      = ∑ j : Fin A.natDegree, (companionMat A ^ k) j j := by simp [Matrix.trace]
    _ = ∑ j : Fin A.natDegree, (redPow A (k + j.1)).coeff j.1 :=
        Finset.sum_congr rfl fun j _ => companionMat_pow_apply hA h1 k j j
    _ = ∑ j ∈ Finset.range A.natDegree, (redPow A (k + j)).coeff j :=
        Fin.sum_univ_eq_sum_range (fun j => (redPow A (k + j)).coeff j) A.natDegree


/-! ## 4. The algebraic Euler trace formula -/

/-- The diagonal trace sum of the reduced powers of `X`: the trace of `companionMat A ^ k`. -/
noncomputable def diagSum {R : Type*} [CommRing R] (A : R[X]) (k : ℕ) : R :=
  ∑ j ∈ Finset.range A.natDegree, (redPow A (k + j)).coeff j

/-- The residue-side sum: the top coefficient of `(X^k · A') mod A`, expanded in the
coefficients of `A`. -/
noncomputable def derivTrace {R : Type*} [CommRing R] (A : R[X]) (k : ℕ) : R :=
  ∑ v ∈ Finset.range A.natDegree,
    A.coeff (v + 1) * ((v : R) + 1) * (redPow A (k + v)).coeff (A.natDegree - 1)

/-- The key partial-sum identity for the reduced powers. -/
theorem sum_range_add_coeff {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : k < n) {o j : ℕ} (hj : j < n) (hoj : o ≤ j) :
    (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + o)).coeff j) =
      if o + k < n ∧ j ≤ o + k then A.coeff (n - (o + k) + j) else 0 := by
  by_cases hm : o + k < n ∧ j ≤ o + k
  · rw [ite_eq_left hm]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        A.coeff (n - k + i) * (redPow A (i + o)).coeff j =
          if i = j - o then A.coeff (n - k + i) else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hlt : i + o < A.natDegree := by omega
      rw [redPow_eq_self hA hlt, coeff_X_pow]
      by_cases h : i = j - o
      · have h' : j = i + o := by omega
        rw [ite_eq_left h', ite_eq_left h, mul_one]
      · have h' : j ≠ i + o := by omega
        rw [ite_eq_right h', ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hidx : n - k + (j - o) = n - (o + k) + j := by omega
    rw [hidx]
  · rw [ite_eq_right hm]
    by_cases hmn : n ≤ o + k
    · set m := o + k
      set f : ℕ → R := fun v => A.coeff v * (redPow A (m - n + v)).coeff j
      have hfull : (∑ v ∈ Finset.range (n + 1), f v) = 0 :=
        sum_coeff_redPow_eq_zero hA hn hmn j
      have hsplit : (∑ v ∈ Finset.range (n + 1), f v) =
          (∑ v ∈ Finset.range (n - k), f v) + (∑ i ∈ Finset.range (k + 1), f (n - k + i)) := by
        have h := Finset.sum_range_add f (n - k) (k + 1)
        have hnk : n - k + (k + 1) = n + 1 := by omega
        rwa [hnk] at h
      have hhead : (∑ v ∈ Finset.range (n - k), f v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [Finset.mem_range] at hv
        have hlt : m - n + v < A.natDegree := by omega
        have hne : m - n + v ≠ j := by omega
        dsimp only [f]
        rw [coeff_redPow_of_lt hA hlt hne, mul_zero]
      rw [hhead, zero_add] at hsplit
      rw [hfull] at hsplit
      calc (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + o)).coeff j)
          = ∑ i ∈ Finset.range (k + 1), f (n - k + i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hidx : m - n + (n - k + i) = i + o := by omega
            dsimp only [f]
            rw [hidx]
        _ = 0 := hsplit.symm
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hlt : i + o < A.natDegree := by omega
      have hne : i + o ≠ j := by omega
      rw [coeff_redPow_of_lt hA hlt hne, mul_zero]

/-- The Newton-type triangular system for the diagonal trace sums. -/
theorem sum_diagSum_eq {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : k < n) :
    (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * diagSum A i) = (n - k) * A.coeff (n - k) := by
  unfold diagSum
  simp only [hn]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range n,
      (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + j)).coeff j) =
        if j + k < n then A.coeff (n - k) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h := sum_range_add_coeff hA hn hk (o := j) (j := j) hj (le_refl j)
    by_cases hc : j + k < n
    · have hcond : j + k < n ∧ j ≤ j + k := ⟨hc, by omega⟩
      have hidx : n - (j + k) + j = n - k := by omega
      rw [ite_eq_left hcond] at h
      rw [hidx] at h
      rw [ite_eq_left hc]
      exact h
    · have hcond : ¬(j + k < n ∧ j ≤ j + k) := fun h' => hc h'.1
      rw [ite_eq_right hcond] at h
      rw [ite_eq_right hc]
      exact h
  rw [Finset.sum_congr rfl hinner]
  have hnk : n - k + k = n := by omega
  have hiff : ∀ j, (j + k < n) ↔ j ∈ Finset.range (n - k) := fun j => by
    rw [Finset.mem_range]
    omega
  simp only [hiff]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.range_mono (by omega))]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_sub (by omega : k ≤ n)]

/-- The same triangular system for the residue-side sums. -/
theorem sum_derivTrace_eq {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : k < n) :
    (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * derivTrace A i) =
      (n - k) * A.coeff (n - k) := by
  unfold derivTrace
  simp only [hn]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ v ∈ Finset.range n,
      (∑ i ∈ Finset.range (k + 1),
        A.coeff (n - k + i) *
          (A.coeff (v + 1) * ((v : R) + 1) * (redPow A (i + v)).coeff (n - 1))) =
      (A.coeff (v + 1) * ((v : R) + 1)) *
        (if v + k < n ∧ n - 1 ≤ v + k then A.coeff (n - (v + k) + (n - 1)) else 0) := by
    intro v hv
    rw [Finset.mem_range] at hv
    have h := sum_range_add_coeff hA hn hk (o := v) (j := n - 1) (by omega) (by omega)
    calc (∑ i ∈ Finset.range (k + 1),
          A.coeff (n - k + i) *
            (A.coeff (v + 1) * ((v : R) + 1) * (redPow A (i + v)).coeff (n - 1)))
        = (A.coeff (v + 1) * ((v : R) + 1)) *
            ∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + v)).coeff (n - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (A.coeff (v + 1) * ((v : R) + 1)) *
            (if v + k < n ∧ n - 1 ≤ v + k then A.coeff (n - (v + k) + (n - 1)) else 0) := by
          rw [h]
  rw [Finset.sum_congr rfl hinner]
  have hiff : ∀ v, (v + k < n ∧ n - 1 ≤ v + k) ↔ v = n - 1 - k := fun v => by omega
  simp only [hiff]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hidx1 : n - 1 - k + 1 = n - k := by omega
  have hidx2 : n - (n - 1 - k + k) + (n - 1) = n := by omega
  rw [hidx1, hidx2]
  have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
  rw [hcn, mul_one]
  calc A.coeff (n - k) * (((n - 1 - k : ℕ) : R) + 1)
      = A.coeff (n - k) * ((n - k : ℕ) : R) := by
        congr 1
        rw [← Nat.cast_add_one, hidx1]
    _ = ((n - k : ℕ) : R) * A.coeff (n - k) := mul_comm _ _
    _ = (n - k) * A.coeff (n - k) := by simp only [Nat.cast_sub (by omega : k ≤ n)]

/-- The recurrence for the diagonal trace sums. -/
theorem diagSum_add {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : n ≤ k) :
    diagSum A k = - ∑ i ∈ Finset.range n, A.coeff i * diagSum A (k - n + i) := by
  unfold diagSum
  simp only [hn]
  have h1 : ∀ j ∈ Finset.range n, (redPow A (k + j)).coeff j =
      - ∑ i ∈ Finset.range n, A.coeff i * (redPow A (k - n + i + j)).coeff j := by
    intro j _
    have hred := redPow_add hA hn (m := k + j) (by omega)
    rw [hred, coeff_neg, coeff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : k + j - n + i = k - n + i + j := by omega
    rw [coeff_smul_eq, hidx]
  have h2 : (∑ j ∈ Finset.range n, - ∑ i ∈ Finset.range n,
      A.coeff i * (redPow A (k - n + i + j)).coeff j) =
      - ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
        A.coeff i * (redPow A (k - n + i + j)).coeff j :=
    Finset.sum_neg_distrib (fun j => ∑ i ∈ Finset.range n,
      A.coeff i * (redPow A (k - n + i + j)).coeff j)
  have h3 : (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
      A.coeff i * (redPow A (k - n + i + j)).coeff j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        A.coeff i * (redPow A (k - n + i + j)).coeff j := Finset.sum_comm
  rw [Finset.sum_congr rfl h1, h2, h3]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- The recurrence for the residue-side sums. -/
theorem derivTrace_add {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : n ≤ k) :
    derivTrace A k = - ∑ i ∈ Finset.range n, A.coeff i * derivTrace A (k - n + i) := by
  unfold derivTrace
  simp only [hn]
  have h1 : ∀ v ∈ Finset.range n, (redPow A (k + v)).coeff (n - 1) =
      - ∑ i ∈ Finset.range n, A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1) := by
    intro v _
    have hred := redPow_add hA hn (m := k + v) (by omega)
    rw [hred, coeff_neg, coeff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : k + v - n + i = k - n + i + v := by omega
    rw [coeff_smul_eq, hidx]
  have h2 : (∑ v ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (redPow A (k + v)).coeff (n - 1)) =
      ∑ v ∈ Finset.range n, - ∑ i ∈ Finset.range n,
        A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h1 v hv, mul_neg, Finset.mul_sum]
  have h3 : (∑ v ∈ Finset.range n, - ∑ i ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1))) =
      - ∑ v ∈ Finset.range n, ∑ i ∈ Finset.range n,
        A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)) :=
    Finset.sum_neg_distrib (fun v => ∑ i ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)))
  have h4 : (∑ v ∈ Finset.range n, ∑ i ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1))) =
      ∑ i ∈ Finset.range n, ∑ v ∈ Finset.range n,
        A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)) :=
    Finset.sum_comm
  rw [h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- The two triangular systems have the same unique solution, and both sides satisfy the same
recurrence; hence `diagSum A k = derivTrace A k` for every `k`. -/
theorem diagSum_eq_derivTrace {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) (k : ℕ) : diagSum A k = derivTrace A k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < n
    · have hs := sum_diagSum_eq hA hn hk
      have hd := sum_derivTrace_eq hA hn hk
      have hdiff : (∑ i ∈ Finset.range (k + 1),
          A.coeff (n - k + i) * (diagSum A i - derivTrace A i)) = 0 := by
        have hsplit : (∑ i ∈ Finset.range (k + 1),
            A.coeff (n - k + i) * (diagSum A i - derivTrace A i)) =
            (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * diagSum A i) -
            (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * derivTrace A i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, hs, hd, sub_self]
      rw [Finset.sum_range_succ] at hdiff
      have hzero : (∑ i ∈ Finset.range k,
          A.coeff (n - k + i) * (diagSum A i - derivTrace A i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih i (by omega), sub_self, mul_zero]
      rw [hzero, zero_add] at hdiff
      have hidx : n - k + k = n := by omega
      rw [hidx] at hdiff
      have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
      rw [hcn, one_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    · rw [diagSum_add hA hn (by omega), derivTrace_add hA hn (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ih (k - n + i) (by omega)]

/-- The residue-side sum is the top coefficient of `(X^k · A') mod A`. -/
theorem derivTrace_eq_coeff {R : Type*} [CommRing R] {A : R[X]} {n : ℕ}
    (hn : A.natDegree = n) (k : ℕ) :
    derivTrace A k = ((X ^ k * derivative A) %ₘ A).coeff (A.natDegree - 1) := by
  have hA1 : A = ∑ i ∈ Finset.range (n + 1), A.coeff i • X ^ i := by
    conv_lhs => rw [A.as_sum_range' (n + 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ => (smul_X_eq_monomial (a := A.coeff i) (n := i)).symm
  have hderiv : derivative A = ∑ v ∈ Finset.range n, A.coeff (v + 1) • (C ((v : R) + 1) * X ^ v) := by
    conv_lhs => rw [hA1, map_sum, Finset.sum_range_succ']
    have h0 : derivative (A.coeff 0 • (X : R[X]) ^ 0) = 0 := by
      rw [map_smul, derivative_X_pow, Nat.cast_zero, C_0, zero_mul, smul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, derivative_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hmul : (X : R[X]) ^ k * derivative A =
      ∑ v ∈ Finset.range n, A.coeff (v + 1) • (C ((v : R) + 1) * X ^ (k + v)) := by
    rw [hderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc (X : R[X]) ^ k * (A.coeff (v + 1) • (C ((v : R) + 1) * X ^ v))
        = A.coeff (v + 1) • ((X : R[X]) ^ k * (C ((v : R) + 1) * X ^ v)) := by rw [mul_smul_comm]
      _ = A.coeff (v + 1) • (C ((v : R) + 1) * (X : R[X]) ^ (k + v)) := by
          rw [← mul_assoc, mul_comm (X ^ k), mul_assoc, ← pow_add]
  have hmod : (X ^ k * derivative A) %ₘ A =
      ∑ v ∈ Finset.range n, A.coeff (v + 1) • ((C ((v : R) + 1) * X ^ (k + v)) %ₘ A) := by
    rw [hmul, ← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [map_smul, modByMonicHom_apply]
  rw [hmod, coeff_finset_sum]
  unfold derivTrace
  simp only [hn]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coeff_smul_eq, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]
  dsimp only [redPow]
  ring

/-- **Euler's trace formula for the companion matrix.**  For a monic `A` of degree `n ≥ 1` and
any `P`, the trace of `P(companionMat A)` is the coefficient of `X^(n-1)` in `(P · A') mod A`,
i.e. the residue at infinity of `P · A' / A`. -/
theorem euler_trace_formula_companion {R : Type*} [CommRing R] {A P : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) :
    Matrix.trace (Polynomial.aeval (companionMat A) P) =
      ((Polynomial.derivative A * P) %ₘ A).coeff (A.natDegree - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, A.natDegree = n := ⟨A.natDegree, rfl⟩
  have hdiag : ∀ k, diagSum A k = derivTrace A k := diagSum_eq_derivTrace hA hn
  have hL : Matrix.trace (Polynomial.aeval (companionMat A) P) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * derivTrace A k := by
    rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_companionMat_pow hA h1 k]
    change P.coeff k • diagSum A k = P.coeff k * derivTrace A k
    rw [hdiag k, smul_eq_mul]
  have hR : ((Polynomial.derivative A * P) %ₘ A).coeff (A.natDegree - 1) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * derivTrace A k := by
    have hP : derivative A * P =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (derivative A * X ^ k) := by
      conv_lhs => rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_X_eq_monomial, mul_smul_comm]
    have hmod : (derivative A * P) %ₘ A =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • ((derivative A * X ^ k) %ₘ A) := by
      rw [hP, ← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, modByMonicHom_apply]
    rw [hmod, coeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_smul_eq, derivTrace_eq_coeff hn k, mul_comm (derivative A) (X ^ k)]
  rw [hL, hR]


/-! ## 5. The residue at infinity: linearity, degree bounds and exact differentials -/

theorem resInf_eq_coeff {R : Type*} [CommRing R] {A : R[X]} (h1 : 1 ≤ A.natDegree) (N : R[X]) :
    resInf N A = (N %ₘ A).coeff (A.natDegree - 1) := by
  unfold resInf
  exact ite_eq_right (by omega)

theorem resInf_add {R : Type*} [CommRing R] (N₁ N₂ A : R[X]) :
    resInf (N₁ + N₂) A = resInf N₁ A + resInf N₂ A := by
  unfold resInf
  by_cases h : A.natDegree = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, add_zero]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_modByMonic, coeff_add]

theorem resInf_smul {R : Type*} [CommRing R] (c : R) (N A : R[X]) :
    resInf (c • N) A = c * resInf N A := by
  unfold resInf
  by_cases h : A.natDegree = 0
  · rw [ite_eq_left h, ite_eq_left h, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, smul_modByMonic, coeff_smul_eq]

theorem resInf_zero {R : Type*} [CommRing R] (A : R[X]) : resInf 0 A = 0 := by
  unfold resInf
  by_cases h : A.natDegree = 0
  · simp [h]
  · simp [h]

/-- If the numerator has degree at least two below the denominator, the residue at infinity
vanishes. -/
theorem resInf_eq_zero_of_natDegree_add_two_le {R : Type*} [CommRing R] {N A : R[X]} (hA : A.Monic)
    (h : N.natDegree + 2 ≤ A.natDegree) : resInf N A = 0 := by
  rw [resInf_eq_coeff (by omega), modByMonic_eq_self_of_natDegree_lt hA (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The top coefficient of a product. -/
theorem coeff_mul_of_le {R : Type*} [CommRing R] (p q : R[X]) {m b : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ b) :
    (p * q).coeff (m + b) = p.coeff m * q.coeff b := by
  rw [coeff_mul, Finset.sum_eq_single (m, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : m < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : b < x.2 := by
        by_contra h2'
        have h2'' : x.2 ≤ b := Nat.le_of_not_lt h2'
        have hx1 : x.1 = m := by omega
        have hx2 : x.2 = b := by omega
        exact hne (Prod.ext hx1 hx2)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h
    rw [Finset.mem_antidiagonal] at h
    omega

/-- In characteristic 2 the second derivative vanishes. -/
theorem derivative_derivative_eq_zero_char2 {R : Type*} [CommRing R] [CharP R 2] (p : R[X]) :
    derivative (derivative p) = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_zero]
  have hdvd : 2 ∣ (n + 2) * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  have hcast : ((n + 2 : ℕ) : R) * ((n + 1 : ℕ) : R) = 0 := by
    rw [← Nat.cast_mul, (CharP.cast_eq_zero_iff R 2 _).mpr hdvd]
  have h : (((n + 1 : ℕ) : R) + 1) * ((n : R) + 1) = 0 := by
    have e1 : ((n + 1 : ℕ) : R) + 1 = ((n + 2 : ℕ) : R) := by push_cast; ring
    have e2 : (n : R) + 1 = ((n + 1 : ℕ) : R) := by push_cast; ring
    rw [e1, e2, hcast]
  rw [mul_assoc, h, mul_zero]

theorem sq_add_char2 {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
  rw [h, CharTwo.add_self_eq_zero, add_zero]

/-- **Exact differentials have zero residue at infinity** in characteristic 2: for a monic `V`
of positive degree and any `U`, the residue of `(U/V)' = (U'V + UV')/V²` at infinity vanishes. -/
theorem resInf_derivative_sq_eq_zero_char2 {K : Type*} [Field K] [CharP K 2] {U V : K[X]}
    (hV : V.Monic) (h1 : 1 ≤ V.natDegree) :
    resInf (derivative U * V + U * derivative V) (V ^ 2) = 0 := by
  set R := U %ₘ V
  set Q := U /ₘ V
  have hR : R.natDegree < V.natDegree :=
    natDegree_modByMonic_lt U hV (ne_one_of_one_le_natDegree h1)
  have hU : U = R + V * Q := (modByMonic_add_div U V).symm
  have hUV : U * V = R * V + V ^ 2 * Q := by rw [hU]; ring
  have hdV2 : derivative (V ^ 2) = 0 := by
    rw [sq, derivative_mul]
    have h2' : derivative V * V + V * derivative V = derivative V * V + derivative V * V := by ring
    rw [h2', CharTwo.add_self_eq_zero]
  have hN : derivative U * V + U * derivative V = derivative (R * V) + V ^ 2 * derivative Q := by
    rw [← derivative_mul, hUV, derivative_add, derivative_mul, derivative_mul, hdV2, zero_mul,
      zero_add]
  have hdeg : (derivative (R * V)).natDegree + 2 ≤ (V ^ 2).natDegree := by
    have h1' : (derivative (R * V)).natDegree ≤ (R * V).natDegree - 1 := natDegree_derivative_le _
    have h2' : (R * V).natDegree ≤ R.natDegree + V.natDegree := natDegree_mul_le
    have h3' : (V ^ 2).natDegree = 2 * V.natDegree := by
      rw [natDegree_pow' (by rw [hV.leadingCoeff, one_pow]; exact one_ne_zero)]
    omega
  have hmod : (derivative U * V + U * derivative V) %ₘ V ^ 2 = derivative (R * V) := by
    rw [hN, add_modByMonic]
    have hz : (V ^ 2 * derivative Q) %ₘ V ^ 2 = 0 := by
      rw [modByMonic_eq_zero_iff_dvd (hV.pow 2)]
      exact ⟨derivative Q, rfl⟩
    rw [hz, add_zero, modByMonic_eq_self_of_natDegree_lt (hV.pow 2) (by omega)]
  have h1' : 1 ≤ (V ^ 2).natDegree := by
    have h3' : (V ^ 2).natDegree = 2 * V.natDegree := by
      rw [natDegree_pow' (by rw [hV.leadingCoeff, one_pow]; exact one_ne_zero)]
    omega
  rw [resInf_eq_coeff h1', hmod]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Partial fractions and the local residue sum.**  If the reduction of `N` modulo
`A = ∏ i, P i` is the partial-fraction expansion `∑ i, N_i · ∏_{j ≠ i} P j` with
`deg N_i < deg P_i`, then the residue at infinity of `N / A` is the sum of the local residues
`resInf (N_i) (P_i)`. -/
theorem local_residue_sum_partial_fraction {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (P : ι → K[X]) (hP : ∀ i ∈ S, (P i).Monic) (N : K[X]) (Ni : ι → K[X])
    (hNi : ∀ i ∈ S, (Ni i).natDegree < (P i).natDegree)
    (hdecomp : N %ₘ (∏ i ∈ S, P i) = ∑ i ∈ S, Ni i * ∏ j ∈ S.erase i, P j) :
    resInf N (∏ i ∈ S, P i) = ∑ i ∈ S, resInf (Ni i) (P i) := by
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    set A : K[X] := ∏ i ∈ S, P i
    have hA_deg : A.natDegree = ∑ i ∈ S, (P i).natDegree := natDegree_prod_of_monic S P hP
    have hA1 : 1 ≤ A.natDegree := by
      have hPi : 1 ≤ (P i₀).natDegree := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (hNi i₀ hi₀))
      have hle : (P i₀).natDegree ≤ ∑ j ∈ S, (P j).natDegree :=
        Finset.single_le_sum (f := fun j => (P j).natDegree) (fun j _ => Nat.zero_le _) hi₀
      omega
    rw [resInf_eq_coeff hA1, hdecomp, coeff_finset_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    set Ahat : K[X] := ∏ j ∈ S.erase i, P j
    have hAhat_monic : Ahat.Monic :=
      monic_prod_of_monic (S.erase i) P (fun j hj => hP j (Finset.mem_of_mem_erase hj))
    have hA_split : A = P i * Ahat := (Finset.mul_prod_erase S P hi).symm
    have hPi1 : 1 ≤ (P i).natDegree := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (hNi i hi))
    have hdeg_sum : A.natDegree = (P i).natDegree + Ahat.natDegree := by
      rw [hA_split, (hP i hi).natDegree_mul hAhat_monic]
    have hcoeff : (Ni i * Ahat).coeff (A.natDegree - 1) = (Ni i).coeff ((P i).natDegree - 1) := by
      have hidx : A.natDegree - 1 = (P i).natDegree - 1 + Ahat.natDegree := by omega
      rw [hidx, coeff_mul_of_le (Ni i) Ahat (Nat.le_sub_one_of_lt (hNi i hi)) (le_refl _),
        hAhat_monic.coeff_natDegree, mul_one]
    rw [hcoeff, resInf_eq_coeff hPi1, modByMonic_eq_self_of_natDegree_lt (hP i hi) (hNi i hi)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [resInf]


/-! ## 6. Characteristic 2: the coset derivative identities and the Step 3 collapse -/

/-- **Coset Frobenius derivative identities.**  For `F₀ = R + F₁ Q` over a characteristic-2
ring: `(F₀² + X F₁²)' = F₁²`, and the Witt mod-2 `A'/2` identity
`F₁ F₁' + G' = (R')² + (F₁')² (Q² + X) + F₁² (Q')²` with `G = F₀ F₀' + X F₁ F₁'`. -/
theorem char2_deriv_frob_coset {R : Type*} [CommRing R] [CharP R 2] (F₁ Rr Q : R[X]) :
    derivative ((Rr + F₁ * Q) ^ 2 + X * F₁ ^ 2) = F₁ ^ 2 ∧
    F₁ * derivative F₁ +
        derivative ((Rr + F₁ * Q) * derivative (Rr + F₁ * Q) + X * F₁ * derivative F₁) =
      derivative Rr ^ 2 + derivative F₁ ^ 2 * (Q ^ 2 + X) + F₁ ^ 2 * derivative Q ^ 2 := by
  set F₀ : R[X] := Rr + F₁ * Q
  have hdF₀₂ : derivative (F₀ ^ 2) = 0 := by
    rw [sq, derivative_mul]
    have h2 : derivative F₀ * F₀ + F₀ * derivative F₀ = derivative F₀ * F₀ + derivative F₀ * F₀ := by
      ring
    rw [h2, CharTwo.add_self_eq_zero]
  have hdF₁₂ : derivative (F₁ ^ 2) = 0 := by
    rw [sq, derivative_mul]
    have h2 : derivative F₁ * F₁ + F₁ * derivative F₁ = derivative F₁ * F₁ + derivative F₁ * F₁ := by
      ring
    rw [h2, CharTwo.add_self_eq_zero]
  have hdF₀ : derivative F₀ = derivative Rr + derivative F₁ * Q + F₁ * derivative Q := by
    rw [derivative_add, derivative_mul]
    ring
  have hdF₀sq : derivative F₀ ^ 2 =
      derivative Rr ^ 2 + derivative F₁ ^ 2 * Q ^ 2 + F₁ ^ 2 * derivative Q ^ 2 := by
    rw [hdF₀]
    have h3 : (derivative Rr + derivative F₁ * Q + F₁ * derivative Q) ^ 2 =
        derivative Rr ^ 2 + (derivative F₁ * Q) ^ 2 + (F₁ * derivative Q) ^ 2 := by
      rw [sq_add_char2, sq_add_char2]
    rw [h3, mul_pow, mul_pow]
  have hdG : derivative (F₀ * derivative F₀ + X * F₁ * derivative F₁) =
      derivative F₀ ^ 2 + F₁ * derivative F₁ + X * derivative F₁ ^ 2 := by
    have hX : X * F₁ * derivative F₁ = X * (F₁ * derivative F₁) := by ring
    rw [derivative_add, hX, derivative_mul, derivative_mul, derivative_mul,
      derivative_derivative_eq_zero_char2, derivative_derivative_eq_zero_char2, derivative_X]
    ring
  constructor
  · rw [derivative_add, hdF₀₂, derivative_mul, derivative_X, one_mul, hdF₁₂, mul_zero, add_zero,
      zero_add]
  · rw [hdG, hdF₀sq]
    have hcancel : F₁ * derivative F₁ + (derivative Rr ^ 2 + derivative F₁ ^ 2 * Q ^ 2 +
        F₁ ^ 2 * derivative Q ^ 2 + F₁ * derivative F₁ + X * derivative F₁ ^ 2) =
        derivative Rr ^ 2 + derivative F₁ ^ 2 * Q ^ 2 + F₁ ^ 2 * derivative Q ^ 2 +
        (F₁ * derivative F₁ + F₁ * derivative F₁) + X * derivative F₁ ^ 2 := by ring
    rw [hcancel, CharTwo.add_self_eq_zero, add_zero]
    ring

/-- **Squarefull primes die.**  If `P^e ∣ F₁` with `e ≥ 2`, then `P^(e+1) ∣ (F₁')³`, so
`(F₁')³ / F₁` is regular at `P`. -/
theorem dvd_pow_derivative_cube_of_sq {R : Type*} [CommRing R] [CharP R 2] (P F : R[X]) (e : ℕ)
    (he : 2 ≤ e) (hdvd : P ^ e ∣ F) : P ^ (e + 1) ∣ derivative F ^ 3 := by
  obtain ⟨B, rfl⟩ := hdvd
  have hdF : derivative (P ^ e * B) =
      C (e : R) * P ^ (e - 1) * derivative P * B + P ^ e * derivative B := by
    rw [derivative_mul, derivative_pow]
  by_cases hev : Even e
  · have hcast : (e : R) = 0 := by rw [CharTwo.natCast_eq_ite, ite_eq_left hev]
    have hdF' : derivative (P ^ e * B) = P ^ e * derivative B := by
      rw [hdF, hcast, C_0]
      ring
    rw [hdF']
    have hpow : (P ^ e * derivative B) ^ 3 = P ^ (3 * e) * derivative B ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm e 3]
    rw [hpow]
    refine ⟨P ^ (3 * e - (e + 1)) * derivative B ^ 3, ?_⟩
    have hidx : e + 1 + (3 * e - (e + 1)) = 3 * e := by omega
    rw [← mul_assoc, ← pow_add, hidx]
  · have hcast : (e : R) = 1 := by rw [CharTwo.natCast_eq_ite, ite_eq_right hev]
    have hdF' : derivative (P ^ e * B) =
        P ^ (e - 1) * (derivative P * B + P * derivative B) := by
      rw [hdF, hcast, C_1, one_mul]
      have hp : P ^ e = P ^ (e - 1) * P := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp]
      ring
    rw [hdF']
    have hpow : (P ^ (e - 1) * (derivative P * B + P * derivative B)) ^ 3 =
        P ^ (3 * (e - 1)) * (derivative P * B + P * derivative B) ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm (e - 1) 3]
    rw [hpow]
    refine ⟨P ^ (3 * (e - 1) - (e + 1)) * (derivative P * B + P * derivative B) ^ 3, ?_⟩
    have hidx : e + 1 + (3 * (e - 1) - (e + 1)) = 3 * (e - 1) := by omega
    rw [← mul_assoc, ← pow_add, hidx]

/-- The polarization identity for the cubic monomial in characteristic 2. -/
theorem char2_polar_cubic {R : Type*} [CommRing R] [CharP R 2] (Q U V : R[X]) :
    (Q + U + V) ^ 3 + (Q + U) ^ 3 + (Q + V) ^ 3 + Q ^ 3 = U * V ^ 2 + U ^ 2 * V := by
  have h4 : ((4 : ℕ) : R[X]) = 0 := (CharP.cast_eq_zero_iff (R[X]) 2 4).mpr (by decide)
  have h6 : ((6 : ℕ) : R[X]) = 0 := (CharP.cast_eq_zero_iff (R[X]) 2 6).mpr (by decide)
  have h2 : ((2 : ℕ) : R[X]) = 0 := (CharP.cast_eq_zero_iff (R[X]) 2 2).mpr (by decide)
  have h3 : ((3 : ℕ) : R[X]) = 1 := by
    rw [CharTwo.natCast_eq_ite]
    have : ¬ Even 3 := by decide
    rw [ite_eq_right this]
  calc (Q + U + V) ^ 3 + (Q + U) ^ 3 + (Q + V) ^ 3 + Q ^ 3
      = ((4 : ℕ) : R[X]) * Q ^ 3 +
        ((6 : ℕ) : R[X]) * (Q ^ 2 * U + Q ^ 2 * V + Q * U ^ 2 + Q * V ^ 2 + Q * U * V) +
        ((2 : ℕ) : R[X]) * (U ^ 3 + V ^ 3) +
        ((3 : ℕ) : R[X]) * (U ^ 2 * V + U * V ^ 2) := by ring
    _ = U * V ^ 2 + U ^ 2 * V := by rw [h4, h6, h2, h3]; ring

/-- The third discrete difference of the cubic monomial vanishes in characteristic 2. -/
theorem char2_third_diff_cubic {R : Type*} [CommRing R] [CharP R 2] (Q U V W : R[X]) :
    (Q + U + V + W) ^ 3 + (Q + U + V) ^ 3 + (Q + U + W) ^ 3 + (Q + V + W) ^ 3 +
      (Q + U) ^ 3 + (Q + V) ^ 3 + (Q + W) ^ 3 + Q ^ 3 = 0 := by
  have h8 : ((8 : ℕ) : R[X]) = 0 := (CharP.cast_eq_zero_iff (R[X]) 2 8).mpr (by decide)
  have h12 : ((12 : ℕ) : R[X]) = 0 := (CharP.cast_eq_zero_iff (R[X]) 2 12).mpr (by decide)
  have h4 : ((4 : ℕ) : R[X]) = 0 := (CharP.cast_eq_zero_iff (R[X]) 2 4).mpr (by decide)
  have h6 : ((6 : ℕ) : R[X]) = 0 := (CharP.cast_eq_zero_iff (R[X]) 2 6).mpr (by decide)
  calc (Q + U + V + W) ^ 3 + (Q + U + V) ^ 3 + (Q + U + W) ^ 3 + (Q + V + W) ^ 3 +
        (Q + U) ^ 3 + (Q + V) ^ 3 + (Q + W) ^ 3 + Q ^ 3
      = ((8 : ℕ) : R[X]) * Q ^ 3 +
        ((12 : ℕ) : R[X]) * (Q ^ 2 * U + Q ^ 2 * V + Q ^ 2 * W + Q * U ^ 2 + Q * V ^ 2 +
          Q * W ^ 2 + Q * U * V + Q * U * W + Q * V * W) +
        ((4 : ℕ) : R[X]) * (U ^ 3 + V ^ 3 + W ^ 3) +
        ((6 : ℕ) : R[X]) * (U ^ 2 * V + U ^ 2 * W + V ^ 2 * U + V ^ 2 * W + W ^ 2 * U +
          W ^ 2 * V + U * V * W) := by ring
    _ = 0 := by rw [h8, h12, h4, h6]; ring

/-- The finite-place cubic trace form of Theorem 3.1 Step 3: the residue at the finite places of
`F₁` of `W · Q³`, where `W` carries the factors `(F₁')² · H / R` reduced modulo `F₁`. -/
noncomputable def finitePlaceCubic {R : Type*} [CommRing R] (F₁ W Q : R[X]) : R :=
  resInf (W * Q ^ 3) F₁

/-- **Theorem 3.1 Step 3, finite-place collapse.**  For fixed `F₁` and weight `W`, the cubic
trace form `Q ↦ resInf (W Q³) F₁` has vanishing third discrete difference, and its polar
alternating bilinear form is `resInf (W (U V² + U² V)) F₁`, matching eq. (3.4). -/
theorem coset_finite_place_quadratic_collapse_step3 {R : Type*} [CommRing R] [CharP R 2]
    (F₁ Wt Q U V W : R[X]) :
    finitePlaceCubic F₁ Wt (Q + U + V + W) + finitePlaceCubic F₁ Wt (Q + U + V) +
      finitePlaceCubic F₁ Wt (Q + U + W) + finitePlaceCubic F₁ Wt (Q + V + W) +
      finitePlaceCubic F₁ Wt (Q + U) + finitePlaceCubic F₁ Wt (Q + V) +
      finitePlaceCubic F₁ Wt (Q + W) + finitePlaceCubic F₁ Wt Q = 0 ∧
    finitePlaceCubic F₁ Wt (Q + U + V) + finitePlaceCubic F₁ Wt (Q + U) +
      finitePlaceCubic F₁ Wt (Q + V) + finitePlaceCubic F₁ Wt Q =
      resInf (Wt * (U * V ^ 2 + U ^ 2 * V)) F₁ := by
  constructor
  · calc finitePlaceCubic F₁ Wt (Q + U + V + W) + finitePlaceCubic F₁ Wt (Q + U + V) +
          finitePlaceCubic F₁ Wt (Q + U + W) + finitePlaceCubic F₁ Wt (Q + V + W) +
          finitePlaceCubic F₁ Wt (Q + U) + finitePlaceCubic F₁ Wt (Q + V) +
          finitePlaceCubic F₁ Wt (Q + W) + finitePlaceCubic F₁ Wt Q
        = resInf (Wt * (Q + U + V + W) ^ 3 + Wt * (Q + U + V) ^ 3 + Wt * (Q + U + W) ^ 3 +
          Wt * (Q + V + W) ^ 3 + Wt * (Q + U) ^ 3 + Wt * (Q + V) ^ 3 + Wt * (Q + W) ^ 3 +
          Wt * Q ^ 3) F₁ := by
            unfold finitePlaceCubic
            simp only [← resInf_add]
      _ = resInf (Wt * ((Q + U + V + W) ^ 3 + (Q + U + V) ^ 3 + (Q + U + W) ^ 3 +
          (Q + V + W) ^ 3 + (Q + U) ^ 3 + (Q + V) ^ 3 + (Q + W) ^ 3 + Q ^ 3)) F₁ := by
            congr 1; ring
      _ = 0 := by rw [char2_third_diff_cubic, mul_zero, resInf_zero]
  · calc finitePlaceCubic F₁ Wt (Q + U + V) + finitePlaceCubic F₁ Wt (Q + U) +
          finitePlaceCubic F₁ Wt (Q + V) + finitePlaceCubic F₁ Wt Q
        = resInf (Wt * (Q + U + V) ^ 3 + Wt * (Q + U) ^ 3 + Wt * (Q + V) ^ 3 + Wt * Q ^ 3) F₁ := by
            unfold finitePlaceCubic
            simp only [← resInf_add]
      _ = resInf (Wt * ((Q + U + V) ^ 3 + (Q + U) ^ 3 + (Q + V) ^ 3 + Q ^ 3)) F₁ := by
            congr 1; ring
      _ = resInf (Wt * (U * V ^ 2 + U ^ 2 * V)) F₁ := by rw [char2_polar_cubic]

/-- The polar form of the finite-place cubic trace is the sum of the local residues at the
primes dividing `F₁` (the local traces of Theorem 3.1 eq. (3.4)). -/
theorem polar_form_eq_sum_local_residues {K : Type*} [Field K] [CharP K 2] {ι : Type*}
    [DecidableEq ι] (S : Finset ι) (P : ι → K[X]) (hP : ∀ i ∈ S, (P i).Monic) (Wt U V : K[X])
    (Ni : ι → K[X]) (hNi : ∀ i ∈ S, (Ni i).natDegree < (P i).natDegree)
    (hdecomp : (Wt * (U * V ^ 2 + U ^ 2 * V)) %ₘ (∏ i ∈ S, P i) =
      ∑ i ∈ S, Ni i * ∏ j ∈ S.erase i, P j) :
    resInf (Wt * (U * V ^ 2 + U ^ 2 * V)) (∏ i ∈ S, P i) = ∑ i ∈ S, resInf (Ni i) (P i) :=
  local_residue_sum_partial_fraction S P hP (Wt * (U * V ^ 2 + U ^ 2 * V)) Ni hNi hdecomp


end Char2Chowla.Part11
