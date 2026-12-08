/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26aLiouvilleSquareDivisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.Content

/-! # The square-divisor expansion and affine changes on each CRT class -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part5 (muZMod2 split0 split1)

local notation "A₂" => (ZMod 2)[X]

theorem prod_lambda_eq_sum_prod_mu {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → A₂)
    (hF : ∀ i ∈ S, F i ≠ 0) :
    ∏ i ∈ S, lambdaZMod2 (F i) =
      ∑ d ∈ S.pi (fun i => squareDivisorRoots (F i)),
        ∏ i ∈ S.attach, muZMod2 (F i.1 /ₘ (d i.1 i.2) ^ 2) := by
  classical
  exact (Finset.prod_congr rfl (fun i hi => lambda_eq_sum_mu_squareDivisors (hF i hi))).trans
    (Finset.prod_sum S (fun i => squareDivisorRoots (F i)) (fun i D => muZMod2 (F i /ₘ D ^ 2)))

theorem forall_square_dvd_iff_lcm_square_dvd {ι : Type*} (S : Finset ι) (d : ι → A₂)
    (F : A₂) : (∀ i ∈ S, d i ^ 2 ∣ F) ↔ (S.lcm d) ^ 2 ∣ F := by
  simp only [square_dvd_iff_dvd_frobeniusSquareRoot, Finset.lcm_dvd_iff]

/-- Given one solution, all the simultaneous square-divisibility constraints
are equivalent to one class modulo the square of the lcm. -/
theorem square_divisor_class_iff {ι : Type*} (S : Finset ι) (d h : ι → A₂) (r F : A₂)
    (hr : ∀ i ∈ S, d i ^ 2 ∣ r + h i) :
    (∀ i ∈ S, d i ^ 2 ∣ F + h i) ↔ (S.lcm d) ^ 2 ∣ F - r := by
  rw [← forall_square_dvd_iff_lcm_square_dvd]
  constructor
  · intro hF i hi
    simpa only [add_sub_add_right_eq_sub] using dvd_sub (hF i hi) (hr i hi)
  · intro hF i hi
    have heq : F + h i = (F - r) + (r + h i) := by ring
    rw [heq]
    exact dvd_add (hF i hi) (hr i hi)

/-- Each quotient has its own square slope, even though the CRT class is common. -/
theorem quotient_on_square_divisor_class
    {D d r h : A₂} (hd : d.Monic) (hdD : d ∣ D) (hr : d ^ 2 ∣ r + h) (G : A₂) :
    (D ^ 2 * G + r + h) /ₘ d ^ 2 =
      (D /ₘ d) ^ 2 * G + (r + h) /ₘ d ^ 2 := by
  obtain ⟨c, hc⟩ := hdD
  obtain ⟨a, ha⟩ := hr
  have hDc : D /ₘ d = c :=
    (congrArg (· /ₘ d) hc).trans (mul_divByMonic_cancel_left c hd)
  have hra : (r + h) /ₘ d ^ 2 = a :=
    (congrArg (· /ₘ d ^ 2) ha).trans (mul_divByMonic_cancel_left a (hd.pow 2))
  rw [hDc, hra, add_assoc, ha, hc]
  have hmul : (d * c) ^ 2 * G + d ^ 2 * a = d ^ 2 * (c ^ 2 * G + a) := by ring
  rw [hmul, mul_divByMonic_cancel_left _ (hd.pow 2)]

/-- In the Frobenius coordinates a square affine dilation has the same slope
in each coordinate. -/
theorem split_square_affine (c G a : A₂) :
    split0 (c ^ 2 * G + a) = c * split0 G + split0 a ∧
      split1 (c ^ 2 * G + a) = c * split1 G + split1 a := by
  apply Char2Chowla.Part5.frobenius_split_unique (F := c ^ 2 * G + a)
  calc
    _ = c ^ 2 * G + a := (Char2Chowla.Part5.frobenius_split_exists _).symm
    _ = c ^ 2 * ((split0 G) ^ 2 + X * (split1 G) ^ 2) +
        ((split0 a) ^ 2 + X * (split1 a) ^ 2) :=
      congrArg₂ (fun U V => c ^ 2 * U + V)
        (Char2Chowla.Part5.frobenius_split_exists G)
        (Char2Chowla.Part5.frobenius_split_exists a)
    _ = _ := by rw [CharTwo.add_sq, CharTwo.add_sq]; ring

/-- Cross-multiplying the shifts retains injectivity after passing to the CRT class. -/
theorem cross_mul_ne_of_ne_on_square_divisor_class
    {D d e r h k : A₂} (hD : D ≠ 0) (hd : d.Monic) (he : e.Monic)
    (hdD : d ∣ D) (heD : e ∣ D) (hhr : d ^ 2 ∣ r + h) (hkr : e ^ 2 ∣ r + k)
    (hhk : h ≠ k) :
    (D /ₘ e) ^ 2 * ((r + h) /ₘ d ^ 2) ≠
      (D /ₘ d) ^ 2 * ((r + k) /ₘ e ^ 2) := by
  obtain ⟨c, hc⟩ := hdD
  obtain ⟨c', hc'⟩ := heD
  obtain ⟨a, ha⟩ := hhr
  obtain ⟨a', ha'⟩ := hkr
  have hdQ : D /ₘ d = c :=
    (congrArg (· /ₘ d) hc).trans (mul_divByMonic_cancel_left c hd)
  have heQ : D /ₘ e = c' :=
    (congrArg (· /ₘ e) hc').trans (mul_divByMonic_cancel_left c' he)
  have hhQ : (r + h) /ₘ d ^ 2 = a :=
    (congrArg (· /ₘ d ^ 2) ha).trans (mul_divByMonic_cancel_left a (hd.pow 2))
  have hkQ : (r + k) /ₘ e ^ 2 = a' :=
    (congrArg (· /ₘ e ^ 2) ha').trans (mul_divByMonic_cancel_left a' (he.pow 2))
  rw [hdQ, heQ, hhQ, hkQ]
  intro H
  apply hhk
  apply add_left_cancel (a := r)
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  calc
    D ^ 2 * (r + h) = (d ^ 2 * e ^ 2) * (c' ^ 2 * a) := by rw [hc', ha]; ring
    _ = (d ^ 2 * e ^ 2) * (c ^ 2 * a') := by rw [H]
    _ = D ^ 2 * (r + k) := by rw [hc, ha']; ring

private abbrev MonicPoly (n : ℕ) := {p : A₂ // p.Monic ∧ p.natDegree = n}

private theorem monic_affine_degree {Q r G : A₂} (hQ : Q.Monic) (hG : G.Monic)
    (hr : r.degree < Q.degree) :
    (Q * G + r).Monic ∧ (Q * G + r).natDegree = Q.natDegree + G.natDegree := by
  have hlt : r.degree < (Q * G).degree := by
    rw [degree_mul, degree_eq_natDegree hG.ne_zero]
    exact hr.trans_le (le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le G.natDegree))
  exact ⟨(hQ.mul hG).add_of_left hlt,
    (natDegree_add_eq_left_of_degree_lt hlt).trans (natDegree_mul hQ.ne_zero hG.ne_zero)⟩

private theorem recompose_residue {F Q r : A₂} (h : F %ₘ Q = r) :
    Q * (F /ₘ Q) + r = F := by
  calc
    _ = F %ₘ Q + Q * (F /ₘ Q) := by rw [h, add_comm]
    _ = F := modByMonic_add_div F Q

/-- A monic congruence class of degree (n) is parametrized by monic quotients of
degree (n-deg Q), including the unit modulus. -/
noncomputable def monicClassEquiv {Q r : A₂} (hQ : Q.Monic)
    (hr : r.degree < Q.degree) {n : ℕ} (hn : Q.natDegree ≤ n) :
    MonicPoly (n - Q.natDegree) ≃ {F : MonicPoly n // F.1 %ₘ Q = r} where
  toFun G := by
    have h := monic_affine_degree hQ G.2.1 hr
    refine ⟨⟨Q * G.1 + r, h.1, ?_⟩, ?_⟩
    · rw [h.2, G.2.2]; omega
    · exact (div_modByMonic_unique G.1 r hQ ⟨add_comm _ _, hr⟩).2
  invFun F := by
    have heq := recompose_residue F.2
    have hnF : (F.1.1 /ₘ Q) ≠ 0 := by
      intro hz
      have hfr : r = F.1.1 := by simpa [hz] using heq
      rw [hfr, degree_eq_natDegree F.1.2.1.ne_zero, F.1.2.2,
        degree_eq_natDegree hQ.ne_zero] at hr
      exact (not_lt_of_ge (by exact_mod_cast hn)) hr
    have hu : (F.1.1 /ₘ Q).Monic := monic_of_ne_zero hnF
    refine ⟨F.1.1 /ₘ Q, hu, ?_⟩
    have h := (monic_affine_degree hQ hu hr).2
    rw [heq, F.1.2.2] at h
    omega
  left_inv G := Subtype.ext (div_modByMonic_unique G.1 r hQ ⟨add_comm _ _, hr⟩).1
  right_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    change Q * (F.1.1 /ₘ Q) + r = F.1.1
    exact recompose_residue F.2

/-- Exact cardinality of a compatible square-divisor CRT class. -/
theorem card_monic_square_class {D r : A₂} (hD : D.Monic)
    (hr : r.degree < (D ^ 2).degree) {n : ℕ} (hn : 2 * D.natDegree ≤ n) :
    Nat.card {F : MonicPoly n // F.1 %ₘ D ^ 2 = r} = 2 ^ (n - 2 * D.natDegree) := by
  have heq := monicClassEquiv (hD.pow 2) hr (n := n) (by rwa [natDegree_pow])
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card,
    Char2Chowla.Part5.card_monic_deg_zmod2, natDegree_pow]

end Char2Chowla.Part26
