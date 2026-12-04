import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Char2Chowla Part 12: double-Frobenius localization and polynomial CRT Plancherel

This file supplies, unconditionally and over `Mathlib` only, the two polynomial-ring pillars
that bridge `Part2`/`Part4` to the end-to-end `Theorem 1.1` over `𝔽_q[T]`:

* **Section A** — the residue trace pairing `⟨x, y⟩_{M₁} = ((x*y) %ₘ M₁).coeff (M₁.natDegree - 1)`
  on `R₁ := 𝔽_q[X] ⧸ (M₁)`, its non-degeneracy, and the exact orthogonal-complement identity
  `U_H^⊥ = H⁻¹ · V_{d - m_A}` (codimension invariance), together with the odd-`T` shift variant
  and the exact `q^{2h}`-coset Plancherel prefactor cancellation.
* **Section B** — the surjective CRT frequency projection `V_{d-m_A} × V_{d-m_B} ↠ ∏_{P|D₁} 𝔽_{q_P}²`
  with uniform fibers and the resulting product `L¹` average bound.
* **Section C** — the characteristic-2 double-Frobenius algebra behind `Theorem 4.1`: the Euler
  trace numerator splitting, the integration-by-parts square identity, the pure cube law
  `(b + σD)³ / (D² u)`, and the even/odd higher-multiplicity divisibility of `D`.
-/

namespace Char2Chowla.Part12

open Polynomial

/-! ## Section A. Residue pairing and orthogonal complement -/

section PolyHelpers

variable {Fq : Type*} [Field Fq]

lemma natDegree_lt_of_mem_degreeLT {p : Fq[X]} {n : ℕ} (hp : p ∈ degreeLT Fq n) (h0 : p ≠ 0) :
    p.natDegree < n :=
  (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hp)

lemma eq_zero_of_dvd_of_mem_degreeLT {M p : Fq[X]} {n : ℕ} (hn : n ≤ M.natDegree)
    (hp : p ∈ degreeLT Fq n) (hdvd : M ∣ p) : p = 0 := by
  by_contra h0
  have hlt : p.natDegree < M.natDegree := lt_of_lt_of_le (natDegree_lt_of_mem_degreeLT hp h0) hn
  exact not_le_of_gt hlt (natDegree_le_of_dvd hdvd h0)

lemma dvd_of_mk_eq {M x y : Fq[X]}
    (h : Ideal.Quotient.mk (Ideal.span {M}) x = Ideal.Quotient.mk (Ideal.span {M}) y) :
    M ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  exact h

/-- Two polynomials of degree `< n ≤ M.natDegree` with the same residue class modulo `M` are
equal. -/
lemma mk_injective_of_degreeLT_le {M p q : Fq[X]} {n : ℕ} (hn : n ≤ M.natDegree)
    (hp : p ∈ degreeLT Fq n) (hq : q ∈ degreeLT Fq n)
    (h : Ideal.Quotient.mk (Ideal.span {M}) p = Ideal.Quotient.mk (Ideal.span {M}) q) :
    p = q := by
  by_contra hne
  have hmem : p - q ∈ degreeLT Fq n := sub_mem hp hq
  have hlt : (p - q).natDegree < M.natDegree :=
    lt_of_lt_of_le (natDegree_lt_of_mem_degreeLT hmem (sub_ne_zero.mpr hne)) hn
  exact not_le_of_gt hlt (natDegree_le_of_dvd (dvd_of_mk_eq h) (sub_ne_zero.mpr hne))

/-- Two polynomials of degree `< M.natDegree` with the same residue class modulo `M` are equal. -/
lemma mk_injective_on_degreeLT {M p q : Fq[X]}
    (hp : p ∈ degreeLT Fq M.natDegree) (hq : q ∈ degreeLT Fq M.natDegree)
    (h : Ideal.Quotient.mk (Ideal.span {M}) p = Ideal.Quotient.mk (Ideal.span {M}) q) :
    p = q :=
  mk_injective_of_degreeLT_le le_rfl hp hq h

/-- If `a ∈ V_{k_a}` and `b ∈ V_{k_b}` with `k_a + k_b ≤ n + 1`, then the coefficient of `T ^ n`
in `a * b` vanishes. -/
lemma coeff_mul_eq_zero {a b : Fq[X]} {ka kb n : ℕ} (ha : a ∈ degreeLT Fq ka)
    (hb : b ∈ degreeLT Fq kb) (hn : ka + kb ≤ n + 1) : (a * b).coeff n = 0 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  have h1 : a.natDegree < ka := natDegree_lt_of_mem_degreeLT ha ha0
  have h2 : b.natDegree < kb := natDegree_lt_of_mem_degreeLT hb hb0
  have h3 : (a * b).natDegree < n := by
    rw [natDegree_mul ha0 hb0]
    omega
  exact coeff_eq_zero_of_natDegree_lt h3

/-- If `a ∈ V_{k_a}` and `b ∈ V_{k_b}` with `k_a + k_b ≤ n`, then `a * b ∈ V_n`. -/
lemma degree_mul_lt_of_mem_degreeLT {a b : Fq[X]} {ka kb n : ℕ} (ha : a ∈ degreeLT Fq ka)
    (hb : b ∈ degreeLT Fq kb) (hn : ka + kb ≤ n) : (a * b).degree < ↑n := by
  by_cases ha0 : a = 0
  · simp [ha0, degree_zero]
  by_cases hb0 : b = 0
  · simp [hb0, degree_zero]
  have h1 : a.natDegree < ka := natDegree_lt_of_mem_degreeLT ha ha0
  have h2 : b.natDegree < kb := natDegree_lt_of_mem_degreeLT hb hb0
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero ha0 hb0), natDegree_mul ha0 hb0]
  omega

/-- A chosen representative of a residue class modulo `M`. -/
noncomputable def mkRep (M : Fq[X]) (x : Fq[X] ⧸ Ideal.span {M}) : Fq[X] :=
  Classical.choose (Ideal.Quotient.mk_surjective (I := Ideal.span {M}) x)

lemma mk_mkRep (M : Fq[X]) (x : Fq[X] ⧸ Ideal.span {M}) :
    Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x) = x :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective (I := Ideal.span {M}) x)

lemma mk_modByMonic (M : Fq[X]) (p : Fq[X]) :
    Ideal.Quotient.mk (Ideal.span {M}) (p %ₘ M) = Ideal.Quotient.mk (Ideal.span {M}) p := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact dvd_modByMonic_sub p M

/-- Scalar multiplication on the residue ring is multiplication by the constant polynomial. -/
lemma smul_mk {Fq : Type*} [Field Fq] (M : Fq[X]) (c : Fq) (p : Fq[X]) :
    c • Ideal.Quotient.mk (Ideal.span {M}) p =
      Ideal.Quotient.mk (Ideal.span {M}) (C c * p) := by
  rw [← Ideal.Quotient.mk_eq_mk p, ← Submodule.Quotient.mk_smul (Ideal.span {M}) c p,
    smul_eq_C_mul, Ideal.Quotient.mk_eq_mk (C c * p)]

lemma mem_degreeLT_modByMonic {M : Fq[X]} (hM : M.Monic) (p : Fq[X]) :
    p %ₘ M ∈ degreeLT Fq M.natDegree :=
  mem_degreeLT.mpr ((degree_modByMonic_lt p hM).trans_eq (degree_eq_natDegree hM.ne_zero))

/-- The canonical bijection between the residue ring `𝔽_q[X] ⧸ (M)` and the space
`𝔽_q[X]_{M.natDegree}` of representatives of degree `< deg M`. -/
noncomputable def quotientEquivDegreeLT (M : Fq[X]) (hM : M.Monic) :
    (Fq[X] ⧸ Ideal.span {M}) ≃ degreeLT Fq M.natDegree := by
  refine Equiv.ofBijective (fun x => ⟨mkRep M x %ₘ M, mem_degreeLT_modByMonic hM (mkRep M x)⟩)
    ⟨?_, ?_⟩
  · intro x y hxy
    have h : mkRep M x %ₘ M = mkRep M y %ₘ M := by simpa using congr_arg Subtype.val hxy
    calc x = Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x) := (mk_mkRep M x).symm
      _ = Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x %ₘ M) := (mk_modByMonic M _).symm
      _ = Ideal.Quotient.mk (Ideal.span {M}) (mkRep M y %ₘ M) := by rw [h]
      _ = Ideal.Quotient.mk (Ideal.span {M}) (mkRep M y) := mk_modByMonic M _
      _ = y := mk_mkRep M y
  · rintro ⟨r, hr⟩
    refine ⟨Ideal.Quotient.mk (Ideal.span {M}) r, ?_⟩
    apply Subtype.ext
    have hmk : Ideal.Quotient.mk (Ideal.span {M})
        (mkRep M (Ideal.Quotient.mk (Ideal.span {M}) r) %ₘ M) =
        Ideal.Quotient.mk (Ideal.span {M}) r := by
      rw [mk_modByMonic, mk_mkRep]
    exact mk_injective_on_degreeLT (mem_degreeLT_modByMonic hM _) hr hmk

/-! ### A.1. The residue pairing on `R₁ = 𝔽_q[X] ⧸ (M₁)` -/

/-- The top coefficient `((p %ₘ M).coeff (M.natDegree - 1))` of the remainder of `p` modulo `M`. -/
noncomputable def resCoeff (M p : Fq[X]) : Fq := (p %ₘ M).coeff (M.natDegree - 1)

lemma resCoeff_add (M p q : Fq[X]) : resCoeff M (p + q) = resCoeff M p + resCoeff M q := by
  simp only [resCoeff, add_modByMonic, coeff_add]

lemma modByMonic_C_mul {M p : Fq[X]} (hM : M.Monic) (c : Fq) :
    (C c * p) %ₘ M = C c * (p %ₘ M) := by
  have h1 : (C c * p) %ₘ M = (C c * (p %ₘ M)) %ₘ M := by
    refine modByMonic_eq_of_dvd_sub (p₁ := C c * p) (p₂ := C c * (p %ₘ M)) hM ?_
    have hsub : C c * p - C c * (p %ₘ M) = C c * (p - p %ₘ M) := by ring
    rw [hsub]
    have hd : M ∣ p - p %ₘ M := by
      have hneg : p - p %ₘ M = -(p %ₘ M - p) := by ring
      rw [hneg]
      exact dvd_neg.mpr (dvd_modByMonic_sub p M)
    exact dvd_mul_of_dvd_right hd (C c)
  rw [h1, modByMonic_eq_self_iff hM]
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul, degree_zero, degree_eq_natDegree hM.ne_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_C_mul hc]
    exact degree_modByMonic_lt p hM

lemma resCoeff_C_mul {M : Fq[X]} (hM : M.Monic) (c : Fq) (p : Fq[X]) :
    resCoeff M (C c * p) = c * resCoeff M p := by
  simp only [resCoeff, modByMonic_C_mul hM, coeff_C_mul]

lemma resCoeff_eq_of_dvd_sub {M p q : Fq[X]} (hM : M.Monic) (h : M ∣ p - q) :
    resCoeff M p = resCoeff M q := by
  simp only [resCoeff, modByMonic_eq_of_dvd_sub hM h]

lemma resCoeff_eq_of_mk_eq {M p q : Fq[X]} (hM : M.Monic)
    (h : Ideal.Quotient.mk (Ideal.span {M}) p = Ideal.Quotient.mk (Ideal.span {M}) q) :
    resCoeff M p = resCoeff M q :=
  resCoeff_eq_of_dvd_sub hM (dvd_of_mk_eq h)

/-- The residue pairing `⟨x, y⟩_M` on the residue ring `𝔽_q[X] ⧸ (M)`, defined by the top
coefficient of the remainder of `x * y` modulo `M`. -/
noncomputable def pairQ (M : Fq[X]) (x y : Fq[X] ⧸ Ideal.span {M}) : Fq :=
  resCoeff M (mkRep M x * mkRep M y)

lemma pairQ_comm (M : Fq[X]) (x y : Fq[X] ⧸ Ideal.span {M}) :
    pairQ M x y = pairQ M y x := by
  simp only [pairQ, mul_comm]

lemma pairQ_mk_left (M : Fq[X]) (hM : M.Monic) (p : Fq[X]) (y : Fq[X] ⧸ Ideal.span {M}) :
    pairQ M (Ideal.Quotient.mk (Ideal.span {M}) p) y = resCoeff M (p * mkRep M y) := by
  unfold pairQ
  refine resCoeff_eq_of_mk_eq hM ?_
  rw [map_mul, mk_mkRep M (Ideal.Quotient.mk (Ideal.span {M}) p), ← map_mul]

lemma pairQ_mk_mk (M : Fq[X]) (hM : M.Monic) (p q : Fq[X]) :
    pairQ M (Ideal.Quotient.mk (Ideal.span {M}) p) (Ideal.Quotient.mk (Ideal.span {M}) q) =
      resCoeff M (p * q) := by
  rw [pairQ_mk_left M hM]
  refine resCoeff_eq_of_mk_eq hM ?_
  rw [map_mul, mk_mkRep M (Ideal.Quotient.mk (Ideal.span {M}) q), ← map_mul]

lemma pairQ_add_left (M : Fq[X]) (hM : M.Monic) (x₁ x₂ y : Fq[X] ⧸ Ideal.span {M}) :
    pairQ M (x₁ + x₂) y = pairQ M x₁ y + pairQ M x₂ y := by
  have h : M ∣ mkRep M (x₁ + x₂) * mkRep M y - (mkRep M x₁ + mkRep M x₂) * mkRep M y := by
    have hsub : mkRep M (x₁ + x₂) * mkRep M y - (mkRep M x₁ + mkRep M x₂) * mkRep M y =
        (mkRep M (x₁ + x₂) - (mkRep M x₁ + mkRep M x₂)) * mkRep M y := by ring
    rw [hsub]
    have hmk : Ideal.Quotient.mk (Ideal.span {M}) (mkRep M (x₁ + x₂)) =
        Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x₁ + mkRep M x₂) := by
      calc Ideal.Quotient.mk (Ideal.span {M}) (mkRep M (x₁ + x₂)) = x₁ + x₂ := mk_mkRep M _
        _ = Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x₁) +
            Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x₂) := by rw [mk_mkRep, mk_mkRep]
        _ = Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x₁ + mkRep M x₂) := (map_add _ _ _).symm
    exact dvd_mul_of_dvd_left (dvd_of_mk_eq hmk) (mkRep M y)
  unfold pairQ
  rw [resCoeff_eq_of_dvd_sub hM h, add_mul, resCoeff_add]

lemma pairQ_smul_left (M : Fq[X]) (hM : M.Monic) (c : Fq)
    (x y : Fq[X] ⧸ Ideal.span {M}) : pairQ M (c • x) y = c * pairQ M x y := by
  have h : M ∣ mkRep M (c • x) * mkRep M y - (C c * mkRep M x) * mkRep M y := by
    have hsub : mkRep M (c • x) * mkRep M y - (C c * mkRep M x) * mkRep M y =
        (mkRep M (c • x) - C c * mkRep M x) * mkRep M y := by ring
    rw [hsub]
    have hmk : Ideal.Quotient.mk (Ideal.span {M}) (mkRep M (c • x)) =
        Ideal.Quotient.mk (Ideal.span {M}) (C c * mkRep M x) := by
      calc Ideal.Quotient.mk (Ideal.span {M}) (mkRep M (c • x)) = c • x := mk_mkRep M _
        _ = c • Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x) := by rw [mk_mkRep M x]
        _ = Ideal.Quotient.mk (Ideal.span {M}) (C c * mkRep M x) := by
              rw [← Ideal.Quotient.mk_eq_mk (mkRep M x), ← Submodule.Quotient.mk_smul,
                smul_eq_C_mul, Ideal.Quotient.mk_eq_mk (C c * mkRep M x)]
    exact dvd_mul_of_dvd_left (dvd_of_mk_eq hmk) (mkRep M y)
  unfold pairQ
  rw [resCoeff_eq_of_dvd_sub hM h, mul_assoc, resCoeff_C_mul hM]

lemma pairQ_add_right (M : Fq[X]) (hM : M.Monic) (x y₁ y₂ : Fq[X] ⧸ Ideal.span {M}) :
    pairQ M x (y₁ + y₂) = pairQ M x y₁ + pairQ M x y₂ := by
  rw [pairQ_comm, pairQ_add_left M hM, pairQ_comm M y₁ x, pairQ_comm M y₂ x]

lemma pairQ_smul_right (M : Fq[X]) (hM : M.Monic) (c : Fq)
    (x y : Fq[X] ⧸ Ideal.span {M}) : pairQ M x (c • y) = c * pairQ M x y := by
  rw [pairQ_comm, pairQ_smul_left M hM, pairQ_comm M y x]

lemma pairQ_zero_right (M : Fq[X]) (hM : M.Monic) (x : Fq[X] ⧸ Ideal.span {M}) :
    pairQ M x 0 = 0 := by
  have h := pairQ_smul_right M hM 0 x x
  simpa using h

/-- The residue pairing as an `𝔽_q`-bilinear form on the residue ring. -/
noncomputable def pairBilin (M : Fq[X]) (hM : M.Monic) :
    (Fq[X] ⧸ Ideal.span {M}) →ₗ[Fq] (Fq[X] ⧸ Ideal.span {M}) →ₗ[Fq] Fq :=
  LinearMap.mk₂ Fq (pairQ M) (pairQ_add_left M hM) (pairQ_smul_left M hM)
    (pairQ_add_right M hM) (pairQ_smul_right M hM)

@[simp]
lemma pairBilin_apply (M : Fq[X]) (hM : M.Monic) (x y : Fq[X] ⧸ Ideal.span {M}) :
    pairBilin M hM x y = pairQ M x y := rfl

/-- The orthogonal complement of `U` with respect to the residue pairing. -/
noncomputable def orthoSub (M : Fq[X]) (hM : M.Monic)
    (U : Submodule Fq (Fq[X] ⧸ Ideal.span {M})) :
    Submodule Fq (Fq[X] ⧸ Ideal.span {M}) where
  carrier := {z | ∀ u ∈ U, pairQ M u z = 0}
  zero_mem' := fun u _ => pairQ_zero_right M hM u
  add_mem' := fun {a b} ha hb u hu => by rw [pairQ_add_right M hM, ha u hu, hb u hu, add_zero]
  smul_mem' := fun c {a} ha u hu => by rw [pairQ_smul_right M hM, ha u hu, mul_zero]

/-- Non-degeneracy of the residue pairing: every nonzero residue class pairs nontrivially with
some monomial `X ^ j`. -/
theorem pairQ_nondegenerate {M : Fq[X]} (hM : M.Monic)
    {x : Fq[X] ⧸ Ideal.span {M}} (hx : x ≠ 0) :
    ∃ y : Fq[X] ⧸ Ideal.span {M}, pairQ M x y ≠ 0 := by
  set q := mkRep M x %ₘ M
  have hqmem : q ∈ degreeLT Fq M.natDegree := mem_degreeLT_modByMonic hM (mkRep M x)
  have hq0 : q ≠ 0 := by
    intro h
    apply hx
    calc x = Ideal.Quotient.mk (Ideal.span {M}) (mkRep M x) := (mk_mkRep M x).symm
      _ = Ideal.Quotient.mk (Ideal.span {M}) q := (mk_modByMonic M _).symm
      _ = 0 := by rw [h, map_zero]
  have hqdeg : q.natDegree < M.natDegree := natDegree_lt_of_mem_degreeLT hqmem hq0
  set j := M.natDegree - 1 - q.natDegree
  refine ⟨Ideal.Quotient.mk (Ideal.span {M}) (X ^ j), ?_⟩
  rw [pairQ_comm, pairQ_mk_left M hM]
  simp only [resCoeff]
  have hdvd : M ∣ X ^ j * mkRep M x - X ^ j * q := by
    have hsub : X ^ j * mkRep M x - X ^ j * q = X ^ j * (mkRep M x - q) := by ring
    rw [hsub]
    have hmem : mkRep M x - q ∈ Ideal.span {M} := by
      rw [← Ideal.Quotient.eq, mk_modByMonic]
    exact dvd_mul_of_dvd_right (Ideal.mem_span_singleton.mp hmem) (X ^ j)
  rw [modByMonic_eq_of_dvd_sub hM hdvd]
  have hqX : (X ^ j * q).natDegree < M.natDegree := by
    rw [natDegree_mul (pow_ne_zero j X_ne_zero) hq0, natDegree_X_pow]
    omega
  have hqXdeg : (X ^ j * q).degree < M.degree := by
    rw [degree_eq_natDegree hM.ne_zero]
    exact (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero j X_ne_zero) hq0)).mp hqX
  rw [(modByMonic_eq_self_iff hM).mpr hqXdeg]
  have hidx : M.natDegree - 1 = q.natDegree + j := by omega
  rw [hidx, coeff_X_pow_mul, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hq0

end PolyHelpers

/-! ### A.2. The sub-box `U_H` and its orthogonal complement -/

section DegreeLT

lemma finrank_degreeLT {Fq : Type*} [Field Fq] (n : ℕ) :
    Module.finrank Fq (degreeLT Fq n) = n := by
  rw [Module.finrank_eq_card_basis (degreeLT.basis Fq n), Fintype.card_fin]

noncomputable instance instFintypeDegreeLT {Fq : Type*} [Field Fq] [Fintype Fq] (n : ℕ) :
    Fintype (degreeLT Fq n) :=
  Fintype.ofEquiv (Fin n → Fq) (degreeLTEquiv Fq n).symm.toEquiv

lemma card_degreeLT {Fq : Type*} [Field Fq] [Fintype Fq] (n : ℕ) :
    Fintype.card (degreeLT Fq n) = Fintype.card Fq ^ n := by
  rw [Fintype.card_congr (degreeLTEquiv Fq n).toEquiv, Fintype.card_fun, Fintype.card_fin]

end DegreeLT

section Subbox

/-- The `𝔽_q`-linear "sub-box" map `Q ↦ H * Q mod M₁` from `V_n` into the residue ring
`R₁ = 𝔽_q[X] ⧸ (M₁)`. -/
noncomputable def subboxMap {Fq : Type*} [Field Fq] (H M₁ : Fq[X]) (n : ℕ) :
    degreeLT Fq n →ₗ[Fq] (Fq[X] ⧸ Ideal.span {M₁}) where
  toFun Q := Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X]))
  map_add' Q₁ Q₂ := by
    rw [Submodule.coe_add, mul_add, map_add]
  map_smul' c Q := by
    rw [Submodule.coe_smul, smul_eq_C_mul, mul_left_comm, ← smul_mk M₁ c (H * (Q : Fq[X])),
      RingHom.id_apply]

@[simp]
lemma subboxMap_apply {Fq : Type*} [Field Fq] (H M₁ : Fq[X]) (n : ℕ) (Q : degreeLT Fq n) :
    subboxMap H M₁ n Q = Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X])) := rfl

/-- The `𝔽_q`-linear "inverse" map `w ↦ uH * (w mod M₁)` from `V_n` into `R₁`, where `uH` is an
inverse of `H` modulo `M₁`. -/
noncomputable def invMulMap {Fq : Type*} [Field Fq] (M₁ : Fq[X])
    (uH : Fq[X] ⧸ Ideal.span {M₁}) (n : ℕ) :
    degreeLT Fq n →ₗ[Fq] (Fq[X] ⧸ Ideal.span {M₁}) where
  toFun w := uH * Ideal.Quotient.mk (Ideal.span {M₁}) (w : Fq[X])
  map_add' w₁ w₂ := by
    rw [Submodule.coe_add, map_add, mul_add]
  map_smul' c w := by
    rw [Submodule.coe_smul, smul_eq_C_mul, ← smul_mk M₁ c (w : Fq[X]), mul_smul_comm,
      RingHom.id_apply]

@[simp]
lemma invMulMap_apply {Fq : Type*} [Field Fq] (M₁ : Fq[X]) (uH : Fq[X] ⧸ Ideal.span {M₁})
    (n : ℕ) (w : degreeLT Fq n) :
    invMulMap M₁ uH n w = uH * Ideal.Quotient.mk (Ideal.span {M₁}) (w : Fq[X]) := rfl

/-- If `H` is invertible modulo `M₁`, then the sub-box map `Q ↦ H * Q` is injective on `V_n` for
every `n ≤ M₁.natDegree`. -/
lemma subboxMap_injective {Fq : Type*} [Field Fq] {H M₁ : Fq[X]} (hcop : IsCoprime M₁ H)
    {n : ℕ} (hn : n ≤ M₁.natDegree) : Function.Injective (subboxMap H M₁ n) := by
  intro Q₁ Q₂ h
  simp only [subboxMap_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← mul_sub] at h
  have hdvd : M₁ ∣ (Q₁ : Fq[X]) - (Q₂ : Fq[X]) := hcop.dvd_of_dvd_mul_left h
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLT hn (sub_mem Q₁.2 Q₂.2) hdvd))

/-- `H` has a multiplicative inverse modulo `M₁` when `H` and `M₁` are coprime. -/
lemma exists_mul_inv_mk {Fq : Type*} [Field Fq] {H M₁ : Fq[X]} (hcop : IsCoprime M₁ H) :
    ∃ uH : Fq[X] ⧸ Ideal.span {M₁}, uH * Ideal.Quotient.mk (Ideal.span {M₁}) H = 1 := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨Ideal.Quotient.mk (Ideal.span {M₁}) b, ?_⟩
  rw [← map_mul]
  have hmk : Ideal.Quotient.mk (Ideal.span {M₁}) (b * H) =
      Ideal.Quotient.mk (Ideal.span {M₁}) (1 : Fq[X]) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hsub : b * H - 1 = -(a * M₁) := by rw [← hab]; ring
    rw [hsub]
    exact dvd_neg.mpr (by rw [mul_comm]; exact dvd_mul_right M₁ a)
  rw [hmk, map_one]

/-- The inverse map `w ↦ uH * w` is injective on `V_n` for every `n ≤ M₁.natDegree`. -/
lemma invMulMap_injective {Fq : Type*} [Field Fq] {H M₁ : Fq[X]}
    (uH : Fq[X] ⧸ Ideal.span {M₁}) (huH : uH * Ideal.Quotient.mk (Ideal.span {M₁}) H = 1)
    {n : ℕ} (hn : n ≤ M₁.natDegree) : Function.Injective (invMulMap M₁ uH n) := by
  intro w₁ w₂ h
  simp only [invMulMap_apply] at h
  have h' : Ideal.Quotient.mk (Ideal.span {M₁}) (w₁ : Fq[X]) =
      Ideal.Quotient.mk (Ideal.span {M₁}) (w₂ : Fq[X]) := by
    calc Ideal.Quotient.mk (Ideal.span {M₁}) (w₁ : Fq[X])
        = (uH * Ideal.Quotient.mk (Ideal.span {M₁}) H) *
            Ideal.Quotient.mk (Ideal.span {M₁}) (w₁ : Fq[X]) := by rw [huH, one_mul]
      _ = (uH * Ideal.Quotient.mk (Ideal.span {M₁}) (w₁ : Fq[X])) *
            Ideal.Quotient.mk (Ideal.span {M₁}) H := by ring
      _ = (uH * Ideal.Quotient.mk (Ideal.span {M₁}) (w₂ : Fq[X])) *
            Ideal.Quotient.mk (Ideal.span {M₁}) H := by rw [h]
      _ = (uH * Ideal.Quotient.mk (Ideal.span {M₁}) H) *
            Ideal.Quotient.mk (Ideal.span {M₁}) (w₂ : Fq[X]) := by ring
      _ = Ideal.Quotient.mk (Ideal.span {M₁}) (w₂ : Fq[X]) := by rw [huH, one_mul]
  exact Subtype.ext (mk_injective_of_degreeLT_le hn w₁.2 w₂.2 h')

/-- **Orthogonal-complement / codimension invariance.** For `h ≤ m_A ≤ d` with
`d = h + M₁.natDegree`, the orthogonal complement of the sub-box
`U_H = {H * Q mod M₁ : Q ∈ V_{m_A - h}}` inside `R₁` for the residue pairing is exactly
`H⁻¹ · V_{d - m_A}`; in particular its dimension is `d - m_A`, independently of `h`. -/
theorem orthogonal_complement_subbox {Fq : Type*} [Field Fq] {H M₁ : Fq[X]} (hM : M₁.Monic)
    (uH : Fq[X] ⧸ Ideal.span {M₁}) (huH : uH * Ideal.Quotient.mk (Ideal.span {M₁}) H = 1)
    (m_A : ℕ) (hh : H.natDegree ≤ m_A) (hm : m_A ≤ H.natDegree + M₁.natDegree) :
    orthoSub M₁ hM ((subboxMap H M₁ (m_A - H.natDegree)).range) =
      (invMulMap M₁ uH (H.natDegree + M₁.natDegree - m_A)).range := by
  ext z
  constructor
  · intro hz
    set v := mkRep M₁ z
    have hv : z = Ideal.Quotient.mk (Ideal.span {M₁}) v := (mk_mkRep M₁ z).symm
    set v' := H * v %ₘ M₁
    have hv'mem : v' ∈ degreeLT Fq M₁.natDegree := mem_degreeLT_modByMonic hM (H * v)
    have hv'mk : Ideal.Quotient.mk (Ideal.span {M₁}) v' =
        Ideal.Quotient.mk (Ideal.span {M₁}) H * z := by
      rw [mk_modByMonic, map_mul, hv]
    refine ⟨⟨v', ?_⟩, ?_⟩
    · rw [mem_degreeLT]
      by_contra hge
      have hv'0 : v' ≠ 0 := by
        intro h0
        rw [h0, degree_zero] at hge
        exact hge (WithBot.bot_lt_coe _)
      have hv'deg : v'.natDegree < M₁.natDegree := natDegree_lt_of_mem_degreeLT hv'mem hv'0
      have hv'ge : H.natDegree + M₁.natDegree - m_A ≤ v'.natDegree := by
        by_contra hlt
        have hdeg' : v'.degree < ↑(H.natDegree + M₁.natDegree - m_A) := by
          rw [← natDegree_lt_iff_degree_lt hv'0]
          exact Nat.lt_of_not_ge hlt
        exact hge hdeg'
      set j := M₁.natDegree - 1 - v'.natDegree
      have hj : j < m_A - H.natDegree := by omega
      have hXmem : (X ^ j : Fq[X]) ∈ degreeLT Fq (m_A - H.natDegree) := by
        rw [mem_degreeLT, degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hj
      set Q : degreeLT Fq (m_A - H.natDegree) := ⟨X ^ j, hXmem⟩
      have hu : subboxMap H M₁ (m_A - H.natDegree) Q ∈
          (subboxMap H M₁ (m_A - H.natDegree)).range := ⟨Q, rfl⟩
      have hp0 : pairQ M₁ (subboxMap H M₁ (m_A - H.natDegree) Q) z = 0 := hz _ hu
      have hcalc : pairQ M₁ (subboxMap H M₁ (m_A - H.natDegree) Q) z =
          resCoeff M₁ (X ^ j * v') := by
        rw [subboxMap_apply, pairQ_mk_left M₁ hM]
        refine resCoeff_eq_of_mk_eq hM ?_
        calc Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X]) * mkRep M₁ z)
            = Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X])) *
                Ideal.Quotient.mk (Ideal.span {M₁}) (mkRep M₁ z) := map_mul _ _ _
          _ = Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X])) * z := by rw [mk_mkRep]
          _ = (Ideal.Quotient.mk (Ideal.span {M₁}) H *
                Ideal.Quotient.mk (Ideal.span {M₁}) (Q : Fq[X])) * z := by rw [map_mul]
          _ = Ideal.Quotient.mk (Ideal.span {M₁}) (Q : Fq[X]) *
                (Ideal.Quotient.mk (Ideal.span {M₁}) H * z) := by ring
          _ = Ideal.Quotient.mk (Ideal.span {M₁}) (Q : Fq[X]) *
                Ideal.Quotient.mk (Ideal.span {M₁}) v' := by rw [← hv'mk]
          _ = Ideal.Quotient.mk (Ideal.span {M₁}) ((Q : Fq[X]) * v') := (map_mul _ _ _).symm
      have hne : resCoeff M₁ (X ^ j * v') ≠ 0 := by
        simp only [resCoeff]
        have hdeg : (X ^ j * v').natDegree < M₁.natDegree := by
          rw [natDegree_mul (pow_ne_zero j X_ne_zero) hv'0, natDegree_X_pow]
          omega
        have hdeg' : (X ^ j * v').degree < M₁.degree := by
          rw [degree_eq_natDegree hM.ne_zero]
          exact (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero j X_ne_zero) hv'0)).mp hdeg
        rw [(modByMonic_eq_self_iff hM).mpr hdeg']
        have hidx : M₁.natDegree - 1 = v'.natDegree + j := by omega
        rw [hidx, coeff_X_pow_mul, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hv'0
      rw [hcalc] at hp0
      exact hne hp0
    · rw [invMulMap_apply, Subtype.coe_mk, hv'mk, ← mul_assoc, huH, one_mul, hv]
  · rintro ⟨w, rfl⟩ u hu
    obtain ⟨Q, rfl⟩ := hu
    rw [subboxMap_apply, pairQ_mk_left M₁ hM]
    have hmk : Ideal.Quotient.mk (Ideal.span {M₁})
        (H * (Q : Fq[X]) *
          mkRep M₁ (invMulMap M₁ uH (H.natDegree + M₁.natDegree - m_A) w)) =
        Ideal.Quotient.mk (Ideal.span {M₁}) ((Q : Fq[X]) * (w : Fq[X])) := by
      calc Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X]) *
              mkRep M₁ (invMulMap M₁ uH (H.natDegree + M₁.natDegree - m_A) w))
          = Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X])) *
              Ideal.Quotient.mk (Ideal.span {M₁})
                (mkRep M₁ (invMulMap M₁ uH (H.natDegree + M₁.natDegree - m_A) w)) := map_mul _ _ _
        _ = Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X])) *
              invMulMap M₁ uH (H.natDegree + M₁.natDegree - m_A) w := by rw [mk_mkRep]
        _ = Ideal.Quotient.mk (Ideal.span {M₁}) (H * (Q : Fq[X])) *
              (uH * Ideal.Quotient.mk (Ideal.span {M₁}) (w : Fq[X])) := by rw [invMulMap_apply]
        _ = (Ideal.Quotient.mk (Ideal.span {M₁}) H *
              Ideal.Quotient.mk (Ideal.span {M₁}) (Q : Fq[X])) *
              (uH * Ideal.Quotient.mk (Ideal.span {M₁}) (w : Fq[X])) := by rw [map_mul]
        _ = (uH * Ideal.Quotient.mk (Ideal.span {M₁}) H) *
              (Ideal.Quotient.mk (Ideal.span {M₁}) (Q : Fq[X]) *
                Ideal.Quotient.mk (Ideal.span {M₁}) (w : Fq[X])) := by ring
        _ = Ideal.Quotient.mk (Ideal.span {M₁}) (Q : Fq[X]) *
              Ideal.Quotient.mk (Ideal.span {M₁}) (w : Fq[X]) := by rw [huH, one_mul]
        _ = Ideal.Quotient.mk (Ideal.span {M₁}) ((Q : Fq[X]) * (w : Fq[X])) :=
              (map_mul _ _ _).symm
    rw [resCoeff_eq_of_mk_eq hM hmk]
    simp only [resCoeff]
    have hmem : ((Q : Fq[X]) * (w : Fq[X])) ∈ degreeLT Fq M₁.natDegree :=
      mem_degreeLT.mpr (degree_mul_lt_of_mem_degreeLT Q.2 w.2 (by omega))
    have hmem' : ((Q : Fq[X]) * (w : Fq[X])).degree < M₁.degree := by
      rw [degree_eq_natDegree hM.ne_zero]
      exact mem_degreeLT.mp hmem
    rw [(modByMonic_eq_self_iff hM).mpr hmem']
    exact coeff_mul_eq_zero Q.2 w.2 (by omega)

end Subbox

/-! ### A.3. Cardinality, dimension, and the odd-`T` shift -/

section SubboxCorollaries

/-- Cardinality of the image of an injective sub-box map. -/
theorem card_subbox_range {Fq : Type*} [Field Fq] [Fintype Fq] {H M₁ : Fq[X]}
    (hcop : IsCoprime M₁ H) {n : ℕ} (hn : n ≤ M₁.natDegree)
    [Fintype ↥(subboxMap H M₁ n).range] :
    Fintype.card ↥(subboxMap H M₁ n).range = Fintype.card Fq ^ n := by
  rw [← Fintype.card_congr (LinearEquiv.ofInjective (subboxMap H M₁ n)
    (subboxMap_injective hcop hn)).toEquiv, card_degreeLT]

/-- Dimension of the image of an injective sub-box map. -/
theorem finrank_subbox_range {Fq : Type*} [Field Fq] {H M₁ : Fq[X]} (hcop : IsCoprime M₁ H)
    {n : ℕ} (hn : n ≤ M₁.natDegree) :
    Module.finrank Fq ↥(subboxMap H M₁ n).range = n := by
  rw [LinearMap.finrank_range_of_inj (subboxMap_injective hcop hn), finrank_degreeLT]

/-- The sub-box map is injective on `V_n` and its image has `q ^ n` elements and dimension `n`. -/
theorem subbox_injective_and_card {Fq : Type*} [Field Fq] [Fintype Fq] {H M₁ : Fq[X]}
    (hcop : IsCoprime M₁ H) {n : ℕ} (hn : n ≤ M₁.natDegree)
    [Fintype ↥(subboxMap H M₁ n).range] :
    Function.Injective (subboxMap H M₁ n) ∧
      Fintype.card ↥(subboxMap H M₁ n).range = Fintype.card Fq ^ n ∧
      Module.finrank Fq ↥(subboxMap H M₁ n).range = n :=
  ⟨subboxMap_injective hcop hn, card_subbox_range hcop hn, finrank_subbox_range hcop hn⟩

/-- **Codimension invariance**: the orthogonal complement of `U_H` has dimension `d - m_A`,
independently of `h = H.natDegree`. -/
theorem finrank_orthoSub_subbox {Fq : Type*} [Field Fq] {H M₁ : Fq[X]} (hM : M₁.Monic)
    (uH : Fq[X] ⧸ Ideal.span {M₁}) (huH : uH * Ideal.Quotient.mk (Ideal.span {M₁}) H = 1)
    (m_A : ℕ) (hh : H.natDegree ≤ m_A) (hm : m_A ≤ H.natDegree + M₁.natDegree) :
    Module.finrank Fq
      ↥(orthoSub M₁ hM ((subboxMap H M₁ (m_A - H.natDegree)).range)) =
      H.natDegree + M₁.natDegree - m_A := by
  rw [orthogonal_complement_subbox hM uH huH m_A hh hm,
    LinearMap.finrank_range_of_inj (invMulMap_injective uH huH (by omega)), finrank_degreeLT]

/-- The odd-`T` shift variant: for `H' = X * H` one has
`U_{T,H}^⊥ = (T H)⁻¹ · V_{d + 1 - m_A}` whenever `h + 1 ≤ m_A ≤ d + 1`. -/
theorem orthogonal_complement_subbox_shift {Fq : Type*} [Field Fq] {H M₁ : Fq[X]}
    (hM : M₁.Monic) (hH : H ≠ 0)
    (uTH : Fq[X] ⧸ Ideal.span {M₁})
    (huTH : uTH * Ideal.Quotient.mk (Ideal.span {M₁}) (X * H) = 1)
    (m_A : ℕ) (hh : H.natDegree + 1 ≤ m_A) (hm : m_A ≤ H.natDegree + M₁.natDegree + 1) :
    orthoSub M₁ hM ((subboxMap (X * H) M₁ (m_A - (H.natDegree + 1))).range) =
      (invMulMap M₁ uTH ((H.natDegree + 1) + M₁.natDegree - m_A)).range := by
  have hdeg : (X * H).natDegree = H.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hH, natDegree_X, add_comm]
  have h := orthogonal_complement_subbox hM uTH huTH m_A (by omega) (by omega)
  rwa [hdeg] at h

end SubboxCorollaries

/-! ### A.4. The exact `q^{2h}`-coset Plancherel prefactor cancellation -/

section Plancherel

/-- The exact Plancherel prefactor identity over a field: the `h`-dependent exponents cancel,
leaving `q ^ (d + h)`. -/
theorem plancherel_2d_prefactor_exact_cancel {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {h d m_A m_B : ℕ} (hhA : h ≤ m_A) (hhB : h ≤ m_B) (hmA : m_A ≤ d) (hmB : m_B ≤ d) :
    q ^ (2 * h) * (((q ^ (m_A - h) * q ^ (m_B - h)) / (q ^ (d - h)) ^ 2) * q ^ (d - h) *
      q ^ (d - m_A) * q ^ (d - m_B)) = q ^ (d + h) := by
  have hA : q ^ (m_A - h) * q ^ (d - m_A) = q ^ (d - h) := by
    rw [← pow_add, add_comm, Nat.sub_add_sub_cancel hmA hhA]
  have hB : q ^ (m_B - h) * q ^ (d - m_B) = q ^ (d - h) := by
    rw [← pow_add, add_comm, Nat.sub_add_sub_cancel hmB hhB]
  have hC : q ^ (2 * h) * q ^ (d - h) = q ^ (d + h) := by
    rw [← pow_add]
    congr 1
    omega
  have hne : q ^ (d - h) ≠ 0 := pow_ne_zero _ hq
  have h1 : q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - m_A) * q ^ (d - m_B) = (q ^ (d - h)) ^ 2 := by
    calc q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - m_A) * q ^ (d - m_B)
        = (q ^ (m_A - h) * q ^ (d - m_A)) * (q ^ (m_B - h) * q ^ (d - m_B)) := by ring
      _ = q ^ (d - h) * q ^ (d - h) := by rw [hA, hB]
      _ = (q ^ (d - h)) ^ 2 := by ring
  have h2 : ((q ^ (m_A - h) * q ^ (m_B - h)) / (q ^ (d - h)) ^ 2) * q ^ (d - h) * q ^ (d - m_A) *
      q ^ (d - m_B) =
      (q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - m_A) * q ^ (d - m_B)) / q ^ (d - h) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq]
    have hr : q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - h) * q ^ (d - m_A) * q ^ (d - m_B) =
        q ^ (d - h) * (q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - m_A) * q ^ (d - m_B)) := by ring
    rw [hr, mul_div_mul_left _ _ hne]
  calc q ^ (2 * h) * (((q ^ (m_A - h) * q ^ (m_B - h)) / (q ^ (d - h)) ^ 2) * q ^ (d - h) *
          q ^ (d - m_A) * q ^ (d - m_B))
      = q ^ (2 * h) * ((q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - m_A) * q ^ (d - m_B)) /
          q ^ (d - h)) := by rw [h2]
    _ = q ^ (2 * h) * ((q ^ (d - h)) ^ 2 / q ^ (d - h)) := by rw [h1]
    _ = q ^ (2 * h) * q ^ (d - h) := by rw [sq, mul_div_cancel_right₀ _ hne]
    _ = q ^ (d + h) := hC

/-- The same identity over `ℕ`, in its cleared-denominator form. -/
theorem plancherel_2d_prefactor_exact_cancel_nat {q h d m_A m_B : ℕ}
    (hhA : h ≤ m_A) (hhB : h ≤ m_B) (hmA : m_A ≤ d) (hmB : m_B ≤ d) :
    q ^ (2 * h) * (q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - h) * q ^ (d - m_A) * q ^ (d - m_B)) =
      q ^ (d + h) * (q ^ (d - h)) ^ 2 := by
  have hA : q ^ (m_A - h) * q ^ (d - m_A) = q ^ (d - h) := by
    rw [← pow_add, add_comm, Nat.sub_add_sub_cancel hmA hhA]
  have hB : q ^ (m_B - h) * q ^ (d - m_B) = q ^ (d - h) := by
    rw [← pow_add, add_comm, Nat.sub_add_sub_cancel hmB hhB]
  have hC : q ^ (2 * h) * q ^ (d - h) = q ^ (d + h) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - h) * q ^ (d - m_A) * q ^ (d - m_B) =
      q ^ (d - h) * (q ^ (d - h)) ^ 2 := by
    calc q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - h) * q ^ (d - m_A) * q ^ (d - m_B)
        = (q ^ (m_A - h) * q ^ (d - m_A)) * (q ^ (m_B - h) * q ^ (d - m_B)) * q ^ (d - h) := by ring
      _ = q ^ (d - h) * q ^ (d - h) * q ^ (d - h) := by rw [hA, hB]
      _ = q ^ (d - h) * (q ^ (d - h)) ^ 2 := by ring
  rw [h1, ← mul_assoc, hC]

end Plancherel

/-! ## Section B. Polynomial CRT frequency projection and product `L¹` average -/

section CRT

/-- Classical decidability of equality in the residue ring `𝔽_q[X] ⧸ (D₁)`. -/
noncomputable instance instDecidableEqQuotientSpan {Fq : Type*} [Field Fq] (D₁ : Fq[X]) :
    DecidableEq (Fq[X] ⧸ Ideal.span {D₁}) := Classical.decEq _

/-- The single-variable frequency map `w ↦ w mod D₁` from `V_k` into `𝔽_q[X] ⧸ (D₁)`. -/
noncomputable def freqMap {Fq : Type*} [Field Fq] (D₁ : Fq[X]) (k : ℕ) :
    degreeLT Fq k →ₗ[Fq] (Fq[X] ⧸ Ideal.span {D₁}) where
  toFun w := Ideal.Quotient.mk (Ideal.span {D₁}) (w : Fq[X])
  map_add' w₁ w₂ := by rw [Submodule.coe_add, map_add]
  map_smul' c w := by
    rw [Submodule.coe_smul, smul_eq_C_mul, ← smul_mk D₁ c (w : Fq[X]), RingHom.id_apply]

@[simp]
lemma freqMap_apply {Fq : Type*} [Field Fq] (D₁ : Fq[X]) (k : ℕ) (w : degreeLT Fq k) :
    freqMap D₁ k w = Ideal.Quotient.mk (Ideal.span {D₁}) (w : Fq[X]) := rfl

/-- The frequency map is surjective as soon as `D₁.natDegree ≤ k`. -/
lemma freqMap_surjective {Fq : Type*} [Field Fq] {D₁ : Fq[X]} (hD : D₁.Monic) {k : ℕ}
    (hk : D₁.natDegree ≤ k) : Function.Surjective (freqMap D₁ k) := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨⟨r %ₘ D₁, ?_⟩, mk_modByMonic D₁ r⟩
  rw [mem_degreeLT]
  exact lt_of_lt_of_le ((degree_modByMonic_lt r hD).trans_eq (degree_eq_natDegree hD.ne_zero))
    (WithBot.coe_le_coe.mpr hk)

/-- The kernel fiber of the frequency map has `q ^ (k - deg D₁)` elements. -/
lemma card_kernel_fiber {Fq : Type*} [Field Fq] [Fintype Fq] {D₁ : Fq[X]} (hD : D₁.Monic)
    {k : ℕ} (hk : D₁.natDegree ≤ k) :
    Fintype.card {w : degreeLT Fq k // freqMap D₁ k w = 0} =
      Fintype.card Fq ^ (k - D₁.natDegree) := by
  have hmem : ∀ t : degreeLT Fq (k - D₁.natDegree), D₁ * (t : Fq[X]) ∈ degreeLT Fq k := by
    intro t
    rw [mem_degreeLT]
    by_cases ht : (t : Fq[X]) = 0
    · simp [ht, degree_zero]
    · rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hD.ne_zero ht),
        natDegree_mul hD.ne_zero ht]
      have h1 : (t : Fq[X]).natDegree < k - D₁.natDegree :=
        natDegree_lt_of_mem_degreeLT t.2 ht
      omega
  have hmk : ∀ t : degreeLT Fq (k - D₁.natDegree),
      freqMap D₁ k ⟨D₁ * (t : Fq[X]), hmem t⟩ = 0 := by
    intro t
    simp only [freqMap_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right D₁ (t : Fq[X])
  have hbij : Function.Bijective (fun t : degreeLT Fq (k - D₁.natDegree) =>
      (⟨⟨D₁ * (t : Fq[X]), hmem t⟩, hmk t⟩ :
        {w : degreeLT Fq k // freqMap D₁ k w = 0})) := by
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ h
      have hv : (⟨D₁ * (t₁ : Fq[X]), hmem t₁⟩ : degreeLT Fq k) =
          (⟨D₁ * (t₂ : Fq[X]), hmem t₂⟩ : degreeLT Fq k) := congr_arg Subtype.val h
      have h' : D₁ * (t₁ : Fq[X]) = D₁ * (t₂ : Fq[X]) := congr_arg Subtype.val hv
      exact Subtype.ext (mul_left_cancel₀ hD.ne_zero h')
    · rintro ⟨w, hw⟩
      have hw' : Ideal.Quotient.mk (Ideal.span {D₁}) (w : Fq[X]) = 0 := hw
      have hwdvd : D₁ ∣ (w : Fq[X]) := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
        exact hw'
      have hmod : (w : Fq[X]) %ₘ D₁ = 0 := (modByMonic_eq_zero_iff_dvd hD).mpr hwdvd
      have hdiv : D₁ * ((w : Fq[X]) /ₘ D₁) = (w : Fq[X]) := by
        have h := modByMonic_add_div (w : Fq[X]) D₁
        rw [hmod, zero_add] at h
        exact h
      refine ⟨⟨(w : Fq[X]) /ₘ D₁, ?_⟩, ?_⟩
      · rw [mem_degreeLT]
        by_cases hw0 : (w : Fq[X]) = 0
        · simp [hw0, degree_zero]
        · have h1 : (w : Fq[X]).natDegree < k := natDegree_lt_of_mem_degreeLT w.2 hw0
          have hne : (w : Fq[X]) /ₘ D₁ ≠ 0 := by
            intro h0
            apply hw0
            rw [← hdiv, h0, mul_zero]
          have hnd : (w : Fq[X]).natDegree =
              D₁.natDegree + ((w : Fq[X]) /ₘ D₁).natDegree := by
            conv_lhs => rw [← hdiv]
            exact natDegree_mul hD.ne_zero hne
          have h2 : ((w : Fq[X]) /ₘ D₁).natDegree < k - D₁.natDegree := by omega
          exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h2)
      · refine Subtype.ext (Subtype.ext ?_)
        exact hdiv
  rw [← Fintype.card_of_bijective hbij, card_degreeLT]

/-- Every fiber of the frequency map has `q ^ (k - deg D₁)` elements. -/
lemma card_fiber_freqMap {Fq : Type*} [Field Fq] [Fintype Fq] {D₁ : Fq[X]} (hD : D₁.Monic)
    {k : ℕ} (hk : D₁.natDegree ≤ k) (c : Fq[X] ⧸ Ideal.span {D₁}) :
    Fintype.card {w : degreeLT Fq k // freqMap D₁ k w = c} =
      Fintype.card Fq ^ (k - D₁.natDegree) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  set r₀ := r %ₘ D₁
  have hr₀mem : r₀ ∈ degreeLT Fq k := by
    rw [mem_degreeLT]
    exact lt_of_lt_of_le ((degree_modByMonic_lt r hD).trans_eq (degree_eq_natDegree hD.ne_zero))
      (WithBot.coe_le_coe.mpr hk)
  let e : {w : degreeLT Fq k //
      freqMap D₁ k w = Ideal.Quotient.mk (Ideal.span {D₁}) r} ≃
      {w : degreeLT Fq k // freqMap D₁ k w = 0} :=
    { toFun := fun w => ⟨⟨(w : Fq[X]) - r₀, sub_mem w.1.2 hr₀mem⟩, by
        have hw : Ideal.Quotient.mk (Ideal.span {D₁}) (w : Fq[X]) =
            Ideal.Quotient.mk (Ideal.span {D₁}) r := w.2
        simp only [freqMap_apply, map_sub]
        change Ideal.Quotient.mk (Ideal.span {D₁}) (w : Fq[X]) -
          Ideal.Quotient.mk (Ideal.span {D₁}) r₀ = 0
        rw [hw, mk_modByMonic, sub_self]⟩
      invFun := fun w => ⟨⟨(w : Fq[X]) + r₀, add_mem w.1.2 hr₀mem⟩, by
        have hw : Ideal.Quotient.mk (Ideal.span {D₁}) (w : Fq[X]) = 0 := w.2
        simp only [freqMap_apply, map_add]
        change Ideal.Quotient.mk (Ideal.span {D₁}) (w : Fq[X]) +
          Ideal.Quotient.mk (Ideal.span {D₁}) r₀ = Ideal.Quotient.mk (Ideal.span {D₁}) r
        rw [hw, mk_modByMonic, zero_add]⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (by ring))
      right_inv := fun w => Subtype.ext (Subtype.ext (by ring)) }
  rw [Fintype.card_congr e, card_kernel_fiber hD hk]

/-- The two-dimensional CRT frequency projection
`(u₀, v₀) ↦ (v * u₀ mod D₁, v * v₀ mod D₁)`, where `v` is the inverse of `u` modulo `D₁`. -/
noncomputable def freqMap2 {Fq : Type*} [Field Fq] (D₁ : Fq[X]) (kA kB : ℕ)
    (v : Fq[X] ⧸ Ideal.span {D₁}) (p : degreeLT Fq kA × degreeLT Fq kB) :
    (Fq[X] ⧸ Ideal.span {D₁}) × (Fq[X] ⧸ Ideal.span {D₁}) :=
  (v * freqMap D₁ kA p.1, v * freqMap D₁ kB p.2)

/-- **Surjectivity of the CRT frequency projection** on `V_{d - m_A} × V_{d - m_B}`. -/
theorem crt_freq_projection_surjective {Fq : Type*} [Field Fq] {D₁ : Fq[X]} (hD : D₁.Monic)
    {kA kB : ℕ} (hkA : D₁.natDegree ≤ kA) (hkB : D₁.natDegree ≤ kB)
    (u v : Fq[X] ⧸ Ideal.span {D₁}) (hvu : v * u = 1) :
    Function.Surjective (freqMap2 D₁ kA kB v) := by
  rintro ⟨cA, cB⟩
  obtain ⟨a, ha⟩ := freqMap_surjective hD hkA (u * cA)
  obtain ⟨b, hb⟩ := freqMap_surjective hD hkB (u * cB)
  refine ⟨(a, b), Prod.ext ?_ ?_⟩
  · simp only [freqMap2]
    rw [ha, ← mul_assoc, hvu, one_mul]
  · simp only [freqMap2]
    rw [hb, ← mul_assoc, hvu, one_mul]

/-- The CRT frequency projection has uniform fibers of cardinality
`q ^ (kA - deg D₁) * q ^ (kB - deg D₁)`. -/
theorem card_fiber_freqMap2 {Fq : Type*} [Field Fq] [Fintype Fq]
    {D₁ : Fq[X]} (hD : D₁.Monic) {kA kB : ℕ} (hkA : D₁.natDegree ≤ kA) (hkB : D₁.natDegree ≤ kB)
    (u v : Fq[X] ⧸ Ideal.span {D₁}) (hvu : v * u = 1)
    (cA cB : Fq[X] ⧸ Ideal.span {D₁}) :
    Fintype.card {p : degreeLT Fq kA × degreeLT Fq kB // freqMap2 D₁ kA kB v p = (cA, cB)} =
      Fintype.card Fq ^ (kA - D₁.natDegree) * Fintype.card Fq ^ (kB - D₁.natDegree) := by
  have hA : ∀ p : degreeLT Fq kA × degreeLT Fq kB, freqMap2 D₁ kA kB v p = (cA, cB) →
      freqMap D₁ kA p.1 = u * cA := by
    intro p hp
    have h1 : v * freqMap D₁ kA p.1 = cA := (Prod.mk.inj hp).1
    calc freqMap D₁ kA p.1 = (v * u) * freqMap D₁ kA p.1 := by rw [hvu, one_mul]
      _ = u * (v * freqMap D₁ kA p.1) := by ring
      _ = u * cA := by rw [h1]
  have hB : ∀ p : degreeLT Fq kA × degreeLT Fq kB, freqMap2 D₁ kA kB v p = (cA, cB) →
      freqMap D₁ kB p.2 = u * cB := by
    intro p hp
    have h2 : v * freqMap D₁ kB p.2 = cB := (Prod.mk.inj hp).2
    calc freqMap D₁ kB p.2 = (v * u) * freqMap D₁ kB p.2 := by rw [hvu, one_mul]
      _ = u * (v * freqMap D₁ kB p.2) := by ring
      _ = u * cB := by rw [h2]
  have hbij : Function.Bijective
      (fun p : {p : degreeLT Fq kA × degreeLT Fq kB // freqMap2 D₁ kA kB v p = (cA, cB)} =>
        ((⟨p.1.1, hA p.1 p.2⟩ : {a : degreeLT Fq kA // freqMap D₁ kA a = u * cA}),
         (⟨p.1.2, hB p.1 p.2⟩ : {b : degreeLT Fq kB // freqMap D₁ kB b = u * cB}))) := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ h
      have h1 : p₁.1.1 = p₂.1.1 := congr_arg (fun x => x.1.1) h
      have h2 : p₁.1.2 = p₂.1.2 := congr_arg (fun x => x.2.1) h
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro ⟨a, b⟩
      refine ⟨⟨(a.1, b.1), ?_⟩, ?_⟩
      · apply Prod.ext
        · simp only [freqMap2]
          rw [a.2, ← mul_assoc, hvu, one_mul]
        · simp only [freqMap2]
          rw [b.2, ← mul_assoc, hvu, one_mul]
      · refine Prod.ext ?_ ?_
        · rfl
        · rfl
  rw [Fintype.card_of_bijective hbij, Fintype.card_prod, card_fiber_freqMap hD hkA,
    card_fiber_freqMap hD hkB]

/-! ### B.1. The product `L¹` average over uniform fibers -/

/-- A product of non-negative reals is monotone in each factor. -/
lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have h0s : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have h1a : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have h1s : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i
        ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right h1a h0s
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left h1s (le_trans h0a h1a)

/-- **Product `L¹` average.** If `Φ : X → ∏_i (E_i × E_i)` is surjective with all fibers of
cardinality `c`, and each local amplitude `g_i ≥ 0` satisfies
`(∑ p, g_i p) / |E_i| ^ 2 ≤ bnd_i`, then the average of `∏_i g_i (Φ x i)` over `X` is at most
`∏_i bnd_i`. -/
theorem crt_product_local_l1_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [Fintype X] [DecidableEq X]
    {E : ι → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (Φ : X → ∀ i, E i × E i) (c : ℕ) (hfiber : ∀ y, Fintype.card {x : X // Φ x = y} = c)
    (g : ∀ i, E i × E i → ℝ) (bnd : ι → ℝ) (hbnd : ∀ i, 0 ≤ bnd i)
    (hg : ∀ i, ∀ p, 0 ≤ g i p)
    (hbound : ∀ i, (∑ p : E i × E i, g i p) / (Fintype.card (E i) : ℝ) ^ 2 ≤ bnd i) :
    (∑ x : X, ∏ i, g i (Φ x i)) / (Fintype.card X : ℝ) ≤ ∏ i, bnd i := by
  have hcardY : Fintype.card (∀ i, E i × E i) = ∏ i, (Fintype.card (E i)) ^ 2 := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fintype.card_prod, sq]
  have hfilter : ∀ y, (Finset.univ.filter (fun x => Φ x = y)).card = c := by
    intro y
    have h1 : Fintype.card {x : X // Φ x = y} =
        (Finset.univ.filter (fun x => Φ x = y)).card :=
      Fintype.card_of_subtype (p := fun x => Φ x = y)
        (Finset.univ.filter (fun x => Φ x = y)) (fun x => by simp)
    rw [← h1, hfiber y]
  have hcardX : Fintype.card X = c * ∏ i, (Fintype.card (E i)) ^ 2 := by
    have h1 : Fintype.card X =
        ∑ y : ∀ i, E i × E i, (Finset.univ.filter (fun x => Φ x = y)).card := by
      have h2 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := Φ)
        (fun x _ => Finset.mem_univ (Φ x))
      simpa using h2
    rw [h1]
    have h2 : ∑ y : ∀ i, E i × E i, (Finset.univ.filter (fun x => Φ x = y)).card =
        ∑ _y : ∀ i, E i × E i, c := Finset.sum_congr rfl (fun y _ => hfilter y)
    rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardY, mul_comm]
  have hsum : ∑ x : X, ∏ i, g i (Φ x i) = (c : ℝ) * ∏ i, ∑ p : E i × E i, g i p := by
    have h1 : ∑ x : X, ∏ i, g i (Φ x i) =
        ∑ y : ∀ i, E i × E i, ∑ x ∈ Finset.univ.filter (fun x => Φ x = y), ∏ i, g i (y i) := by
      rw [← Finset.sum_fiberwise_of_maps_to' (fun x _ => Finset.mem_univ (Φ x))
        (fun y => ∏ i, g i (y i))]
    rw [h1]
    have h2 : ∀ y : ∀ i, E i × E i,
        ∑ x ∈ Finset.univ.filter (fun x => Φ x = y), ∏ i, g i (y i) =
          (c : ℝ) * ∏ i, g i (y i) := by
      intro y
      rw [Finset.sum_const, nsmul_eq_mul, hfilter y]
    simp only [h2, ← Finset.mul_sum]
    rw [← Fintype.prod_sum]
  by_cases hc0 : c = 0
  · rw [hcardX, hc0, zero_mul, Nat.cast_zero, div_zero]
    exact Finset.prod_nonneg (fun i _ => hbnd i)
  · have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
    rw [hsum, hcardX, Nat.cast_mul]
    have hcast : ((∏ i, (Fintype.card (E i)) ^ 2 : ℕ) : ℝ) =
        ∏ i, (Fintype.card (E i) : ℝ) ^ 2 := by
      push_cast
      rfl
    rw [hcast]
    have hS : (c : ℝ) * (∏ i, ∑ p : E i × E i, g i p) /
        ((c : ℝ) * ∏ i, (Fintype.card (E i) : ℝ) ^ 2) =
        ∏ i, ((∑ p : E i × E i, g i p) / (Fintype.card (E i) : ℝ) ^ 2) := by
      rw [mul_div_mul_left _ _ hcR.ne', ← Finset.prod_div_distrib]
    rw [hS]
    exact prod_le_prod_of_nonneg Finset.univ _ _
      (fun i _ => div_nonneg (Finset.sum_nonneg (fun p _ => hg i p)) (by positivity))
      (fun i _ => hbound i)

end CRT

/-! ## Section C. Characteristic-2 double-Frobenius algebra (`Theorem 4.1` core) -/

section DoubleFrobenius

/-! ### C.0. Helpers -/

/-- The image of a polynomial in the fraction field `𝔽_q(T)`. -/
noncomputable def toFr {Fq : Type*} [Field Fq] (p : Fq[X]) : FractionRing Fq[X] :=
  algebraMap Fq[X] (FractionRing Fq[X]) p

lemma toFr_add {Fq : Type*} [Field Fq] (p q : Fq[X]) : toFr (p + q) = toFr p + toFr q :=
  map_add _ _ _

lemma toFr_mul {Fq : Type*} [Field Fq] (p q : Fq[X]) : toFr (p * q) = toFr p * toFr q :=
  map_mul _ _ _

lemma toFr_pow {Fq : Type*} [Field Fq] (p : Fq[X]) (n : ℕ) : toFr (p ^ n) = toFr p ^ n :=
  map_pow _ _ _

lemma toFr_ne_zero {Fq : Type*} [Field Fq] {p : Fq[X]} (hp : p ≠ 0) : toFr p ≠ 0 := by
  intro h
  apply hp
  apply IsFractionRing.injective Fq[X] (FractionRing Fq[X])
  calc algebraMap Fq[X] (FractionRing Fq[X]) p = toFr p := rfl
    _ = 0 := h
    _ = algebraMap Fq[X] (FractionRing Fq[X]) 0 := (map_zero _).symm

lemma char2_nat_cast_eq_zero {Fq : Type*} [Field Fq] [CharP Fq 2] {n : ℕ} (hn : 2 ∣ n) :
    (n : Fq) = 0 :=
  (CharP.cast_eq_zero_iff Fq 2 n).mpr hn

lemma derivative_pow_of_dvd_two {Fq : Type*} [Field Fq] [CharP Fq 2] {p : Fq[X]} {n : ℕ}
    (hn : 2 ∣ n) : (p ^ n).derivative = 0 := by
  rw [derivative_pow, char2_nat_cast_eq_zero hn, map_zero, zero_mul, zero_mul]

/-- Multiplying numerator and denominator of a fraction by the same nonzero element. -/
lemma div_eq_mul_div {K : Type*} [Field K] {a b c : K} (hc : c ≠ 0) : a / b = a * c / (b * c) := by
  rw [mul_div_mul_right _ _ hc]

/-- If `p` is prime and `p ^ (2 * k) ∣ d * d`, then `p ^ k ∣ d`. -/
lemma pow_dvd_of_pow_two_mul_dvd_sq {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) :
    ∀ (k : ℕ) {d : R}, p ^ (2 * k) ∣ d * d → p ^ k ∣ d
  | 0, _, _ => by simp
  | k + 1, d, h => by
    have h1 : p ∣ d * d := (dvd_pow_self p (by omega : 2 * (k + 1) ≠ 0)).trans h
    have hd : p ∣ d := (hp.dvd_or_dvd h1).elim id id
    obtain ⟨d', rfl⟩ := hd
    have h2 : p ^ (2 * k) ∣ d' * d' := by
      have h3 : p ^ (2 + 2 * k) ∣ p ^ 2 * (d' * d') := by
        have h4 : p ^ (2 * (k + 1)) ∣ (p * d') * (p * d') := h
        rw [show (p * d') * (p * d') = p ^ 2 * (d' * d') by ring, show 2 * (k + 1) = 2 + 2 * k by
          omega] at h4
        exact h4
      rw [pow_add] at h3
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp h3
    have hk : p ^ k ∣ d' := pow_dvd_of_pow_two_mul_dvd_sq hp k h2
    rw [pow_succ, mul_comm (p ^ k) p]
    exact mul_dvd_mul_left p hk

/-! ### C.1. The Euler trace numerator splitting -/

/-- The mod-2 Euler trace numerator factorization, in cleared-denominator form: with
`F₀ = A ^ 2 + T B ^ 2` and `F₁ = C ^ 2 + T D ^ 2`, the numerator
`(B ^ 4 + T D ^ 4) * T * (F₀ * B ^ 2 + T * F₁ * D ^ 2)` of the integrand over `F₀ ^ 2 * F₁ ^ 2`
splits as `T B ^ 2 (B ^ 4 + T D ^ 4) * F₀ + T ^ 3 D ^ 6 * F₁ + T ^ 2 B ^ 4 D ^ 2 * F₁`. -/
theorem double_frob_euler_numerator_split {R : Type*} [CommRing R] (T A B C D : R) :
    (B ^ 4 + T * D ^ 4) * T * ((A ^ 2 + T * B ^ 2) * B ^ 2 + T * (C ^ 2 + T * D ^ 2) * D ^ 2) =
      T * B ^ 2 * (B ^ 4 + T * D ^ 4) * (A ^ 2 + T * B ^ 2) +
      T ^ 3 * D ^ 6 * (C ^ 2 + T * D ^ 2) + T ^ 2 * B ^ 4 * D ^ 2 * (C ^ 2 + T * D ^ 2) := by
  ring

/-- The same splitting as an identity of rational functions in `𝔽_q(T)`. -/
theorem double_frob_euler_split_fraction {Fq : Type*} [Field Fq] (A B C D : Fq[X])
    (hF0 : A ^ 2 + X * B ^ 2 ≠ 0) (hF1 : C ^ 2 + X * D ^ 2 ≠ 0) :
    toFr ((B ^ 4 + X * D ^ 4) * X *
        ((A ^ 2 + X * B ^ 2) * B ^ 2 + X * (C ^ 2 + X * D ^ 2) * D ^ 2)) /
      (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2) ^ 2) =
    toFr (X * B ^ 2 * (B ^ 4 + X * D ^ 4)) /
      (toFr (A ^ 2 + X * B ^ 2) * toFr (C ^ 2 + X * D ^ 2) ^ 2) +
    toFr (X ^ 3 * D ^ 6) / (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2)) +
    toFr (X ^ 2 * B ^ 4 * D ^ 2) /
      (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2)) := by
  have h0 : toFr (A ^ 2 + X * B ^ 2) ≠ 0 := toFr_ne_zero hF0
  have h1 : toFr (C ^ 2 + X * D ^ 2) ≠ 0 := toFr_ne_zero hF1
  have hsplit : toFr ((B ^ 4 + X * D ^ 4) * X *
        ((A ^ 2 + X * B ^ 2) * B ^ 2 + X * (C ^ 2 + X * D ^ 2) * D ^ 2)) =
      toFr (X * B ^ 2 * (B ^ 4 + X * D ^ 4)) * toFr (A ^ 2 + X * B ^ 2) +
      toFr (X ^ 3 * D ^ 6) * toFr (C ^ 2 + X * D ^ 2) +
      toFr (X ^ 2 * B ^ 4 * D ^ 2) * toFr (C ^ 2 + X * D ^ 2) := by
    rw [← toFr_mul (X * B ^ 2 * (B ^ 4 + X * D ^ 4)) (A ^ 2 + X * B ^ 2),
      ← toFr_mul (X ^ 3 * D ^ 6) (C ^ 2 + X * D ^ 2),
      ← toFr_mul (X ^ 2 * B ^ 4 * D ^ 2) (C ^ 2 + X * D ^ 2), ← toFr_add, ← toFr_add]
    exact congrArg toFr (double_frob_euler_numerator_split X A B C D)
  have e1 : toFr (X * B ^ 2 * (B ^ 4 + X * D ^ 4)) /
      (toFr (A ^ 2 + X * B ^ 2) * toFr (C ^ 2 + X * D ^ 2) ^ 2) =
      toFr (X * B ^ 2 * (B ^ 4 + X * D ^ 4)) * toFr (A ^ 2 + X * B ^ 2) /
      (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2) ^ 2) := by
    rw [div_eq_mul_div h0]
    congr 1
    ring
  have e2 : toFr (X ^ 3 * D ^ 6) / (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2)) =
      toFr (X ^ 3 * D ^ 6) * toFr (C ^ 2 + X * D ^ 2) /
      (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2) ^ 2) := by
    rw [div_eq_mul_div h1]
    congr 1
    ring
  have e3 : toFr (X ^ 2 * B ^ 4 * D ^ 2) /
      (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2)) =
      toFr (X ^ 2 * B ^ 4 * D ^ 2) * toFr (C ^ 2 + X * D ^ 2) /
      (toFr (A ^ 2 + X * B ^ 2) ^ 2 * toFr (C ^ 2 + X * D ^ 2) ^ 2) := by
    rw [div_eq_mul_div h1]
    congr 1
    ring
  rw [hsplit, e1, e2, e3, ← add_div, ← add_div]

/-! ### C.2. The characteristic-2 integration-by-parts square identity -/

/-- In characteristic 2, the numerator of the derivative of
`V = (T B ^ 6 + T ^ 2 B ^ 2 D ^ 4) / (A ^ 2 + T B ^ 2)` is the square
`(A B ^ 3 + T B ^ 2 D ^ 2) ^ 2`. -/
theorem double_frob_ibp_square {Fq : Type*} [Field Fq] [CharP Fq 2] (A B D : Fq[X]) :
    (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4).derivative * (A ^ 2 + X * B ^ 2) +
      (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4) * (A ^ 2 + X * B ^ 2).derivative =
      (A * B ^ 3 + X * B ^ 2 * D ^ 2) ^ 2 := by
  have h1 : (X * B ^ 6).derivative = B ^ 6 := by
    rw [derivative_mul, derivative_X, one_mul, derivative_pow_of_dvd_two (by norm_num : 2 ∣ 6)]
    ring
  have h2 : (X ^ 2 * B ^ 2 * D ^ 4).derivative = 0 := by
    rw [derivative_mul, derivative_mul, derivative_pow_of_dvd_two (by norm_num : 2 ∣ 2),
      derivative_pow_of_dvd_two (by norm_num : 2 ∣ 2),
      derivative_pow_of_dvd_two (by norm_num : 2 ∣ 4)]
    ring
  have hP : (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4).derivative = B ^ 6 := by
    rw [derivative_add, h1, h2, add_zero]
  have hF : (A ^ 2 + X * B ^ 2).derivative = B ^ 2 := by
    rw [derivative_add, derivative_pow_of_dvd_two (by norm_num : 2 ∣ 2), derivative_mul,
      derivative_X, one_mul, derivative_pow_of_dvd_two (by norm_num : 2 ∣ 2)]
    ring
  rw [hP, hF]
  calc B ^ 6 * (A ^ 2 + X * B ^ 2) + (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4) * B ^ 2
      = A ^ 2 * B ^ 6 + (X * B ^ 8 + X * B ^ 8) + X ^ 2 * B ^ 4 * D ^ 4 := by ring
    _ = A ^ 2 * B ^ 6 + X ^ 2 * B ^ 4 * D ^ 4 := by
          rw [CharTwo.add_self_eq_zero (X * B ^ 8), add_zero]
    _ = (A * B ^ 3) ^ 2 + (X * B ^ 2 * D ^ 2) ^ 2 := by ring
    _ = (A * B ^ 3 + X * B ^ 2 * D ^ 2) ^ 2 := by rw [← CharTwo.add_sq]

/-- The integration-by-parts square identity in `𝔽_q(T)`: `V' = ((A B ^ 3 + T B ^ 2 D ^ 2) / F₀) ^ 2`
for `V = (T B ^ 6 + T ^ 2 B ^ 2 D ^ 4) / F₀`. -/
theorem double_frob_ibp_square_fraction {Fq : Type*} [Field Fq] [CharP Fq 2] (A B D : Fq[X]) :
    (toFr (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4).derivative * toFr (A ^ 2 + X * B ^ 2) +
      toFr (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4) * toFr (A ^ 2 + X * B ^ 2).derivative) /
      toFr (A ^ 2 + X * B ^ 2) ^ 2 =
    (toFr (A * B ^ 3 + X * B ^ 2 * D ^ 2) / toFr (A ^ 2 + X * B ^ 2)) ^ 2 := by
  have hid : toFr (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4).derivative * toFr (A ^ 2 + X * B ^ 2) +
      toFr (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4) * toFr (A ^ 2 + X * B ^ 2).derivative =
      toFr (A * B ^ 3 + X * B ^ 2 * D ^ 2) ^ 2 := by
    rw [← toFr_mul, ← toFr_mul, ← toFr_add, double_frob_ibp_square A B D, toFr_pow]
  rw [hid, div_pow]

/-! ### C.3. The pure cube law -/

/-- The difference between the two sides of the pure cube law is the Artin–Schreier element
`z ^ 2 + z` with `z = σ (b + σ D) ^ 2 / (D u)`. -/
theorem double_frob_pure_cube_artin_schreier {E : Type*} [Field E] [CharP E 2] (σ b D u : E)
    (hu : u ≠ 0) (hD : D ≠ 0) :
    (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2)) +
      (b + σ * D) ^ 3 / (D ^ 2 * u) =
    (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2 + σ * (b + σ * D) ^ 2 / (D * u) := by
  have hsq : (b + σ * D) ^ 2 = b ^ 2 + σ ^ 2 * D ^ 2 := by
    rw [CharTwo.add_sq, mul_pow]
  have h4 : (b ^ 2 + σ ^ 2 * D ^ 2) ^ 2 = b ^ 4 + σ ^ 4 * D ^ 4 := by
    rw [CharTwo.add_sq]
    ring
  have hz2 : (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2 =
      (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2) := by
    calc (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2
        = (σ * (b + σ * D) ^ 2) ^ 2 / (D * u) ^ 2 := div_pow _ _ 2
      _ = σ ^ 2 * ((b + σ * D) ^ 2) ^ 2 / (D ^ 2 * u ^ 2) := by rw [mul_pow, mul_pow]
      _ = σ ^ 2 * (b ^ 4 + σ ^ 4 * D ^ 4) / (D ^ 2 * u ^ 2) := by rw [hsq, h4]
      _ = (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2) := by ring
  have hz : (b + σ * D) ^ 3 / (D ^ 2 * u) =
      b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + σ * (b + σ * D) ^ 2 / (D * u) := by
    have h3 : (b + σ * D) ^ 3 = b ^ 3 + σ ^ 2 * b * D ^ 2 + σ * D * (b + σ * D) ^ 2 := by
      calc (b + σ * D) ^ 3 = (b + σ * D) * (b + σ * D) ^ 2 := by ring
        _ = (b + σ * D) * (b ^ 2 + σ ^ 2 * D ^ 2) := by rw [hsq]
        _ = b ^ 3 + σ ^ 2 * b * D ^ 2 + σ * D * (b ^ 2 + σ ^ 2 * D ^ 2) := by ring
        _ = b ^ 3 + σ ^ 2 * b * D ^ 2 + σ * D * (b + σ * D) ^ 2 := by rw [← hsq]
    rw [h3]
    field_simp
  calc (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2)) +
        (b + σ * D) ^ 3 / (D ^ 2 * u)
      = (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u) + (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2 +
          ((b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u) + σ * (b + σ * D) ^ 2 / (D * u)) := by
            rw [← hz2, hz]
    _ = ((b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u) + (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u)) +
          ((σ * (b + σ * D) ^ 2 / (D * u)) ^ 2 + σ * (b + σ * D) ^ 2 / (D * u)) := by ring
    _ = 0 + ((σ * (b + σ * D) ^ 2 / (D * u)) ^ 2 + σ * (b + σ * D) ^ 2 / (D * u)) := by
          rw [CharTwo.add_self_eq_zero]
    _ = (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2 + σ * (b + σ * D) ^ 2 / (D * u) := zero_add _

/-- **Pure cube law.** For any trace `Tr : E →+ F` into a characteristic-2 group that is
invariant under Frobenius (`Tr (z ^ 2) = Tr z`), the local integrand equals
`(b + σ D) ^ 3 / (D ^ 2 u)`. -/
theorem double_frob_pure_cube_law {E : Type*} [Field E] [CharP E 2] (σ b D u : E)
    (hu : u ≠ 0) (hD : D ≠ 0) {F : Type*} [AddCommGroup F]
    (Tr : E →+ F) (hTr : ∀ z : E, Tr (z ^ 2) = Tr z) :
    Tr (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2)) =
      Tr ((b + σ * D) ^ 3 / (D ^ 2 * u)) := by
  have hz2 : (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2 =
      (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2) := by
    have hsq : (b + σ * D) ^ 2 = b ^ 2 + σ ^ 2 * D ^ 2 := by
      rw [CharTwo.add_sq, mul_pow]
    have h4 : (b ^ 2 + σ ^ 2 * D ^ 2) ^ 2 = b ^ 4 + σ ^ 4 * D ^ 4 := by
      rw [CharTwo.add_sq]
      ring
    calc (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2
        = (σ * (b + σ * D) ^ 2) ^ 2 / (D * u) ^ 2 := div_pow _ _ 2
      _ = σ ^ 2 * ((b + σ * D) ^ 2) ^ 2 / (D ^ 2 * u ^ 2) := by rw [mul_pow, mul_pow]
      _ = σ ^ 2 * (b ^ 4 + σ ^ 4 * D ^ 4) / (D ^ 2 * u ^ 2) := by rw [hsq, h4]
      _ = (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2) := by ring
  have hz : (b + σ * D) ^ 3 / (D ^ 2 * u) =
      b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + σ * (b + σ * D) ^ 2 / (D * u) := by
    have hsq : (b + σ * D) ^ 2 = b ^ 2 + σ ^ 2 * D ^ 2 := by
      rw [CharTwo.add_sq, mul_pow]
    have h3 : (b + σ * D) ^ 3 = b ^ 3 + σ ^ 2 * b * D ^ 2 + σ * D * (b + σ * D) ^ 2 := by
      calc (b + σ * D) ^ 3 = (b + σ * D) * (b + σ * D) ^ 2 := by ring
        _ = (b + σ * D) * (b ^ 2 + σ ^ 2 * D ^ 2) := by rw [hsq]
        _ = b ^ 3 + σ ^ 2 * b * D ^ 2 + σ * D * (b ^ 2 + σ ^ 2 * D ^ 2) := by ring
        _ = b ^ 3 + σ ^ 2 * b * D ^ 2 + σ * D * (b + σ * D) ^ 2 := by rw [← hsq]
    rw [h3]
    field_simp
  calc Tr (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2))
      = Tr (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + (σ * (b + σ * D) ^ 2 / (D * u)) ^ 2) := by
          rw [← hz2]
    _ = Tr (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u) + Tr ((σ * (b + σ * D) ^ 2 / (D * u)) ^ 2) :=
          map_add _ _ _
    _ = Tr (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u) + Tr (σ * (b + σ * D) ^ 2 / (D * u)) := by
          rw [hTr]
    _ = Tr (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + σ * (b + σ * D) ^ 2 / (D * u)) :=
          (map_add _ _ _).symm
    _ = Tr ((b + σ * D) ^ 3 / (D ^ 2 * u)) := by rw [← hz]

/-! ### C.4. Higher-multiplicity exponent divisibility -/

/-- **The double-Frobenius local residue integrand split** (`Theorem 4.1`, algebraic core):
the characteristic-2 Euler trace numerator factorization together with the
integration-by-parts square identity. -/
theorem double_frob_local_residue_integrand_split {Fq : Type*} [Field Fq] [CharP Fq 2]
    (A B C D : Fq[X]) :
    (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4).derivative * (A ^ 2 + X * B ^ 2) +
      (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4) * (A ^ 2 + X * B ^ 2).derivative =
      (A * B ^ 3 + X * B ^ 2 * D ^ 2) ^ 2 ∧
    (B ^ 4 + X * D ^ 4) * X * ((A ^ 2 + X * B ^ 2) * B ^ 2 + X * (C ^ 2 + X * D ^ 2) * D ^ 2) =
      X * B ^ 2 * (B ^ 4 + X * D ^ 4) * (A ^ 2 + X * B ^ 2) +
      X ^ 3 * D ^ 6 * (C ^ 2 + X * D ^ 2) + X ^ 2 * B ^ 4 * D ^ 2 * (C ^ 2 + X * D ^ 2) :=
  ⟨double_frob_ibp_square A B D, double_frob_euler_numerator_split X A B C D⟩
/-- `Theorem 4.1(ii)`: if `F₁ = P ^ e * Q` with `2 ∣ e` and `F₁' = D ^ 2`, then
`P ^ (e / 2) ∣ D` (hence `P ^ e ∣ D ^ 2`). -/
theorem double_frob_higher_multiplicity_even {Fq : Type*} [Field Fq] [CharP Fq 2]
    {P Q D : Fq[X]} (hP : Prime P) {e : ℕ} (he : 2 ∣ e)
    (hF : (P ^ e * Q).derivative = D ^ 2) : P ^ (e / 2) ∣ D := by
  have hdvd : P ^ e ∣ D ^ 2 := by
    rw [← hF, derivative_mul, derivative_pow, char2_nat_cast_eq_zero he]
    simp
  have he2 : e = 2 * (e / 2) := by omega
  rw [he2, sq] at hdvd
  exact pow_dvd_of_pow_two_mul_dvd_sq hP (e / 2) hdvd

/-- `Theorem 4.1(iii)`: if `F₁ = P ^ e * Q` with `Odd e` and `3 ≤ e`, and `F₁' = D ^ 2`, then
`P ^ ((e - 1) / 2) ∣ D` (hence `P ^ (e - 1) ∣ D ^ 2`). -/
theorem double_frob_higher_multiplicity_odd {Fq : Type*} [Field Fq] [CharP Fq 2]
    {P Q D : Fq[X]} (hP : Prime P) {e : ℕ} (he : 3 ≤ e) (hodd : Odd e)
    (hF : (P ^ e * Q).derivative = D ^ 2) : P ^ ((e - 1) / 2) ∣ D := by
  obtain ⟨k, rfl⟩ := hodd
  have hdvd : P ^ (2 * k) ∣ D ^ 2 := by
    rw [← hF, derivative_mul, derivative_pow]
    have hc : ((2 * k + 1 : ℕ) : Fq) = 1 := by
      push_cast
      rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    rw [hc, map_one, one_mul, Nat.add_sub_cancel]
    have hr : P ^ (2 * k) * derivative P * Q + P ^ (2 * k + 1) * derivative Q =
        P ^ (2 * k) * (derivative P * Q + P * derivative Q) := by ring
    rw [hr]
    exact dvd_mul_right _ _
  rw [show (2 * k + 1 - 1) / 2 = k by omega]
  rw [sq] at hdvd
  exact pow_dvd_of_pow_two_mul_dvd_sq hP k hdvd

end DoubleFrobenius

/-! ## Contract-facing aliases -/

alias res_infty_pairing_nondegenerate := pairQ_nondegenerate

alias orthogonal_complement_of_subbox_eq := orthogonal_complement_subbox

end Char2Chowla.Part12
