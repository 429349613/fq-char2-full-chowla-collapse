/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24a1CubicAnnihilation
import Char2Chowla.Part5Char2PolyBridge

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c1: Modulus Decomposition `Q = S² · Q_sf`, AP Frobenius Cosets & Injective Completion

Formalizes Crown Jewel C foundation over `(ZMod 2)[X]`:
1. `existsUnique_sq_mul_sqf`: unique monic factorization `Q = S^2 * Q_sf` with `Q_sf` squarefree.
2. `sqPart`, `sqfPart`, and `frobNormConductor` (`Q_fn = S * Q_sf`).
3. `ap_frob_coset_equiv` (Lemma 1.1): exact equivalence
   `Q ∣ (F - a) ↔ S ∣ (split1 F - split1 a) ∧ Q_fn ∣ (split0 F - apShiftAstar Q hQ a (split1 F))`.
4. `ap_fourier_completion_injective` (Lemma 1.2): `ker(π_{Q*}|_{Y_FN(Q_fn)}) = {0}` whenever
   `IsCoprime Q_fn Q*` and `α + β ≤ deg Q_fn + 2 * deg Q*`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part25c1

open Polynomial Finset
open Char2Chowla.Part24a1
open scoped Classical

/-! ## §1. Unique Square-Times-Squarefree Decomposition `Q = S² · Q_sf` -/

private theorem mult_pow_self {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) (P : (ZMod 2)[X]) :
    Char2Chowla.Part17a.mult (A ^ k) P = k * Char2Chowla.Part17a.mult A P := by
  induction k with
  | zero =>
    unfold Char2Chowla.Part17a.mult
    simp
  | succ n ih =>
    rw [pow_succ, Char2Chowla.Part17a.mult_mul (pow_ne_zero n hA) hA, ih]
    ring

private theorem eq_of_monic_mult_eq {A B : (ZMod 2)[X]} (hAm : A.Monic) (hBm : B.Monic)
    (hm : ∀ P : (ZMod 2)[X], Prime P → Char2Chowla.Part17a.mult A P = Char2Chowla.Part17a.mult B P) :
    A = B := by
  have hsupp : Char2Chowla.Part17a.irredSupp A = Char2Chowla.Part17a.irredSupp B := by
    ext P
    constructor
    · intro hP
      have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have h1 := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
      rw [hm P hPr] at h1
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp h1)
    · intro hP
      have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have h1 := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
      rw [← hm P hPr] at h1
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp h1)
  rw [Char2Chowla.Part17a.eq_prod_irredSupp hAm.ne_zero, Char2Chowla.Part17a.eq_prod_irredSupp hBm.ne_zero, hsupp]
  exact Finset.prod_congr rfl (fun P hP => congrArg (P ^ ·)
    (hm P (Char2Chowla.Part17a.prime_of_mem_irredSupp hP)))

private theorem squarefree_of_prod_primes (S : Finset (ZMod 2)[X]) (hpr : ∀ P ∈ S, Prime P) :
    Squarefree (∏ P ∈ S, P) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hapr := hpr a (Finset.mem_insert_self a s)
    have hspr : ∀ P ∈ s, Prime P := fun P hP => hpr P (Finset.mem_insert_of_mem hP)
    have hs0 : (∏ P ∈ s, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun Q hQ => (hspr Q hQ).ne_zero)
    have hcop : IsCoprime a (∏ P ∈ s, P) :=
      hapr.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
        obtain ⟨Q, hQs, haQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hapr hd
        exact ha ((Char2Chowla.Part17a.prime_dvd_prime_eq hapr (hspr Q hQs) haQ) ▸ hQs))
    intro x hx
    by_contra hnu
    have hx0 : x ≠ 0 := fun h0 => mul_ne_zero hapr.ne_zero hs0 (zero_dvd_iff.mp (by rwa [h0, zero_mul] at hx))
    obtain ⟨p, hpirr, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
    have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
    have hp2 : p * p ∣ a * ∏ P ∈ s, P := dvd_trans (mul_dvd_mul hpx hpx) hx
    rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_right p p) hp2) with hpa | hps
    · have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hp hapr hpa; subst heq
      exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl ((mul_dvd_mul_iff_left hp.ne_zero).mp hp2))
    · have hpa_cop : IsCoprime p a := hp.irreducible.coprime_iff_not_dvd.mpr (fun hpa => by
        have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hp hapr hpa; subst heq
        exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hps))
      exact hp.not_isUnit (ih hspr p ((hpa_cop.mul_left hpa_cop).dvd_of_dvd_mul_left hp2))

/-- **Unique square-times-squarefree factorization** `Q = S^2 * Q_sf` for monic `Q ∈ (ZMod 2)[X]`. -/
theorem existsUnique_sq_mul_sqf (Q : (ZMod 2)[X]) (hQ : Q.Monic) :
    ∃! p : (ZMod 2)[X] × (ZMod 2)[X],
      p.1.Monic ∧ p.2.Monic ∧ Squarefree p.2 ∧ Q = p.1 ^ 2 * p.2 := by
  set I := Char2Chowla.Part17a.irredSupp Q
  set S := ∏ P ∈ I, P ^ (Char2Chowla.Part17a.mult Q P / 2)
  set Qsf := ∏ P ∈ I.filter (fun P => Char2Chowla.Part17a.mult Q P % 2 = 1), P
  have hImon : ∀ P ∈ I, P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero
  have hSm : S.Monic := Polynomial.monic_prod_of_monic I _ (fun P hP => (hImon P hP).pow _)
  have hQsfm : Qsf.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => hImon P (Finset.mem_filter.mp hP).1)
  have hQsf_sqf : Squarefree Qsf := squarefree_of_prod_primes _ (fun P hP =>
    Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1)
  have hfac : Q = S ^ 2 * Qsf := by
    have hQsf_eq : Qsf = ∏ P ∈ I, P ^ (Char2Chowla.Part17a.mult Q P % 2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not I (fun P => Char2Chowla.Part17a.mult Q P % 2 = 1)]
      have h1 : (∏ P ∈ I.filter (fun P => Char2Chowla.Part17a.mult Q P % 2 = 1),
          P ^ (Char2Chowla.Part17a.mult Q P % 2)) = Qsf :=
        Finset.prod_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2, pow_one])
      have h2 : (∏ P ∈ I.filter (fun P => ¬ (Char2Chowla.Part17a.mult Q P % 2 = 1)),
          P ^ (Char2Chowla.Part17a.mult Q P % 2)) = 1 :=
        Finset.prod_eq_one (fun P hP => by
          have hm := (Finset.mem_filter.mp hP).2
          have h0 : Char2Chowla.Part17a.mult Q P % 2 = 0 := by omega
          rw [h0, pow_zero])
      rw [h1, h2, mul_one]
    conv_lhs => rw [Char2Chowla.Part17a.eq_prod_irredSupp hQ.ne_zero]
    rw [hQsf_eq]; dsimp only [S]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [← pow_mul, ← pow_add]; congr 1; omega
  refine ⟨(S, Qsf), ⟨hSm, hQsfm, hQsf_sqf, hfac⟩, ?_⟩
  rintro ⟨S', Qsf'⟩ ⟨hS'm, hQsf'm, hQsf'_sqf, hfac'⟩
  dsimp only at hS'm hQsf'm hQsf'_sqf hfac'
  have hmult_le1 : ∀ A : (ZMod 2)[X], A.Monic → Squarefree A → ∀ P, Char2Chowla.Part17a.mult A P ≤ 1 := by
    intro A hAm hAsqf P
    have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hAm.ne_zero).mp hAsqf
    exact Multiset.nodup_iff_count_le_one.mp hnd P
  have hmeq : ∀ P, Prime P → Char2Chowla.Part17a.mult S' P = Char2Chowla.Part17a.mult S P ∧
      Char2Chowla.Part17a.mult Qsf' P = Char2Chowla.Part17a.mult Qsf P := fun P _ => by
    have h1 := congrArg (fun x => Char2Chowla.Part17a.mult x P) (hfac'.symm.trans hfac)
    rw [Char2Chowla.Part17a.mult_mul (pow_ne_zero 2 hS'm.ne_zero) hQsf'm.ne_zero,
      Char2Chowla.Part17a.mult_mul (pow_ne_zero 2 hSm.ne_zero) hQsfm.ne_zero,
      mult_pow_self hS'm.ne_zero 2, mult_pow_self hSm.ne_zero 2] at h1
    have hb1 := hmult_le1 Qsf' hQsf'm hQsf'_sqf P
    have hb2 := hmult_le1 Qsf hQsfm hQsf_sqf P
    omega
  exact Prod.ext (eq_of_monic_mult_eq hS'm hSm (fun P hP => (hmeq P hP).1))
    (eq_of_monic_mult_eq hQsf'm hQsfm (fun P hP => (hmeq P hP).2))

/-- Square part `S` in the unique factorization `Q = S^2 * Q_sf`. -/
noncomputable def sqPart (Q : (ZMod 2)[X]) (hQ : Q.Monic) : (ZMod 2)[X] :=
  (existsUnique_sq_mul_sqf Q hQ).exists.choose.1

/-- Squarefree part `Q_sf` in the unique factorization `Q = S^2 * Q_sf`. -/
noncomputable def sqfPart (Q : (ZMod 2)[X]) (hQ : Q.Monic) : (ZMod 2)[X] :=
  (existsUnique_sq_mul_sqf Q hQ).exists.choose.2

/-- Reduced Frobenius-norm conductor `Q_fn(Q) = S * Q_sf`. -/
noncomputable def frobNormConductor (Q : (ZMod 2)[X]) (hQ : Q.Monic) : (ZMod 2)[X] :=
  sqPart Q hQ * sqfPart Q hQ

theorem sqPart_props (Q : (ZMod 2)[X]) (hQ : Q.Monic) :
    (sqPart Q hQ).Monic ∧ (sqfPart Q hQ).Monic ∧ Squarefree (sqfPart Q hQ) ∧
      Q = (sqPart Q hQ) ^ 2 * sqfPart Q hQ :=
  (existsUnique_sq_mul_sqf Q hQ).exists.choose_spec

theorem frobNormConductor_monic (Q : (ZMod 2)[X]) (hQ : Q.Monic) :
    (frobNormConductor Q hQ).Monic :=
  (sqPart_props Q hQ).1.mul (sqPart_props Q hQ).2.1

theorem frobNormConductor_natDegree (Q : (ZMod 2)[X]) (hQ : Q.Monic) :
    (frobNormConductor Q hQ).natDegree = (sqPart Q hQ).natDegree + (sqfPart Q hQ).natDegree :=
  Polynomial.natDegree_mul (sqPart_props Q hQ).1.ne_zero (sqPart_props Q hQ).2.1.ne_zero

/-! ## §2. AP Frobenius Coset Equivalence (`Lemma 1.1`) -/

/-- Every polynomial has a square root modulo any monic squarefree `M` over `ZMod 2`. -/
private theorem exists_sq_mod_sqf {M : (ZMod 2)[X]} (hMm : M.Monic) (hMsq : Squarefree M)
    (A : (ZMod 2)[X]) : ∃ W : (ZMod 2)[X], M ∣ W ^ 2 + A := by
  have hprod : ∀ S : Finset (ZMod 2)[X], (∀ P ∈ S, Prime P) →
      ∃ W : (ZMod 2)[X], (∏ P ∈ S, P) ∣ W ^ 2 + A := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert P s hPs ih =>
      intro hpr
      have hPpr := hpr P (Finset.mem_insert_self P s)
      have hspr : ∀ Q ∈ s, Prime Q := fun Q hQ => hpr Q (Finset.mem_insert_of_mem hQ)
      obtain ⟨Ws, hWs⟩ := ih hspr
      have hPmon := Char2Chowla.Part17a.monic_of_ne_zero hPpr.ne_zero
      let _ : Fact (Irreducible P) := ⟨hPpr.irreducible⟩
      let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hPpr.irreducible
      let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
      have hsq_inj : Function.Injective (fun x : AdjoinRoot P => x ^ 2) := by
        intro x y hxy; dsimp only at hxy
        have h0 : (x + y) ^ 2 = 0 := by rw [CharTwo.add_sq, hxy]; exact CharTwo.add_self_eq_zero _
        exact (Char2Chowla.Part17b.add_eq_zero_iff_eq x y).mp (eq_zero_of_pow_eq_zero h0)
      obtain ⟨z, hz⟩ := Finite.surjective_of_injective hsq_inj (AdjoinRoot.mk P A)
      obtain ⟨Wp, rfl⟩ := AdjoinRoot.mk_surjective z
      dsimp only at hz
      have hWp : P ∣ Wp ^ 2 + A := by
        rw [← AdjoinRoot.mk_eq_zero, map_add, map_pow, hz]; exact CharTwo.add_self_eq_zero _
      have hcop : IsCoprime P (∏ Q ∈ s, Q) :=
        hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
          obtain ⟨Q, hQs, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr hd
          exact hPs ((Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hspr Q hQs) hPQ) ▸ hQs))
      have ⟨u, v, huv⟩ := hcop
      refine ⟨Ws * (u * P) + Wp * (v * ∏ Q ∈ s, Q), ?_⟩
      rw [Finset.prod_insert hPs]
      have h1 : P ∣ (Ws * (u * P) + Wp * (v * ∏ Q ∈ s, Q)) ^ 2 + A := by
        rw [CharTwo.add_sq]
        have hmod : v * (∏ Q ∈ s, Q) = 1 - u * P := eq_sub_of_add_eq' huv
        have hsub : (v * ∏ Q ∈ s, Q) ^ 2 = 1 + (u * P) ^ 2 := by
          rw [hmod, Char2Chowla.Part17c.char2_sub_eq_add, CharTwo.add_sq, one_pow]
        rw [mul_pow Ws (u * P) 2, mul_pow Wp (v * ∏ Q ∈ s, Q) 2, hsub]
        have hrew : Ws ^ 2 * (u * P) ^ 2 + Wp ^ 2 * (1 + (u * P) ^ 2) + A =
            (Wp ^ 2 + A) + P * (P * (Ws ^ 2 * u ^ 2 + Wp ^ 2 * u ^ 2)) := by ring
        rw [hrew]; exact dvd_add hWp (dvd_mul_right P _)
      have h2 : (∏ Q ∈ s, Q) ∣ (Ws * (u * P) + Wp * (v * ∏ Q ∈ s, Q)) ^ 2 + A := by
        rw [CharTwo.add_sq]
        have hmod : u * P = 1 - v * ∏ Q ∈ s, Q := eq_sub_of_add_eq huv
        have hsub : (u * P) ^ 2 = 1 + (v * ∏ Q ∈ s, Q) ^ 2 := by
          rw [hmod, Char2Chowla.Part17c.char2_sub_eq_add, CharTwo.add_sq, one_pow]
        rw [mul_pow Ws (u * P) 2, mul_pow Wp (v * ∏ Q ∈ s, Q) 2, hsub]
        have hrew : Ws ^ 2 * (1 + (v * ∏ Q ∈ s, Q) ^ 2) + Wp ^ 2 * (v * ∏ Q ∈ s, Q) ^ 2 + A =
            (Ws ^ 2 + A) + (∏ Q ∈ s, Q) * ((∏ Q ∈ s, Q) * (Ws ^ 2 * v ^ 2 + Wp ^ 2 * v ^ 2)) := by ring
        rw [hrew]; exact dvd_add hWs (dvd_mul_right _ _)
      exact hcop.mul_dvd h1 h2
  have hMeq : M = ∏ P ∈ Char2Chowla.Part17a.irredSupp M, P := by
    conv_lhs => rw [Char2Chowla.Part17a.eq_prod_irredSupp hMm.ne_zero]
    have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hMm.ne_zero).mp hMsq
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have h1 := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
    have hle : Char2Chowla.Part17a.mult M P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd P
    rw [show Char2Chowla.Part17a.mult M P = 1 by omega, pow_one]
  rw [hMeq]; exact hprod _ (fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP)

/-- Chosen square root of `X` modulo `sqfPart Q hQ`. -/
noncomputable def sqrtXModSqf (Q : (ZMod 2)[X]) (hQ : Q.Monic) : (ZMod 2)[X] :=
  (exists_sq_mod_sqf (sqPart_props Q hQ).2.1 (sqPart_props Q hQ).2.2.1 Polynomial.X).choose

theorem sqrtXModSqf_spec (Q : (ZMod 2)[X]) (hQ : Q.Monic) :
    sqfPart Q hQ ∣ (sqrtXModSqf Q hQ) ^ 2 + Polynomial.X :=
  (exists_sq_mod_sqf (sqPart_props Q hQ).2.1 (sqPart_props Q hQ).2.2.1 Polynomial.X).choose_spec

/-- Affine coset shift `A*(F1) = split0 a + sqrtXModSqf Q hQ * (F1 - split1 a)` for `F0 mod Q_fn`. -/
noncomputable def apShiftAstar (Q : (ZMod 2)[X]) (hQ : Q.Monic) (a F1 : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Char2Chowla.Part5.split0 a + sqrtXModSqf Q hQ * (F1 - Char2Chowla.Part5.split1 a)

/-- Helper: `S^2 ∣ A^2 + X B^2 ↔ S ∣ A ∧ S ∣ B` in `(ZMod 2)[X]`. -/
theorem sq_dvd_frobNorm_iff (S A B : (ZMod 2)[X]) :
    S ^ 2 ∣ A ^ 2 + Polynomial.X * B ^ 2 ↔ S ∣ A ∧ S ∣ B := by
  constructor
  · rintro ⟨H, hH⟩
    have hsplit : (Char2Chowla.Part5.split0 H) ^ 2 + Polynomial.X * (Char2Chowla.Part5.split1 H) ^ 2 = H :=
      (Char2Chowla.Part5.frobenius_split_exists H).symm
    have heq : frobNormMap (A, B) =
        frobNormMap (S * Char2Chowla.Part5.split0 H, S * Char2Chowla.Part5.split1 H) := by
      unfold frobNormMap; rw [hH]; conv_lhs => rw [← hsplit]
      ring
    have hpair := frobNormMap_injective heq
    exact ⟨⟨Char2Chowla.Part5.split0 H, congrArg Prod.fst hpair⟩,
      ⟨Char2Chowla.Part5.split1 H, congrArg Prod.snd hpair⟩⟩
  · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
    exact ⟨a' ^ 2 + Polynomial.X * b' ^ 2, by ring⟩

/-- Helper: for squarefree `Qsf` and `W` with `Qsf ∣ W^2 + X`, `Qsf ∣ A^2 + X B^2 ↔ Qsf ∣ A + W B`. -/
private theorem sqf_dvd_frobNorm_iff {Qsf W : (ZMod 2)[X]} (hQsf_m : Qsf.Monic) (hQsf : Squarefree Qsf)
    (hW : Qsf ∣ W ^ 2 + Polynomial.X) (A B : (ZMod 2)[X]) :
    Qsf ∣ A ^ 2 + Polynomial.X * B ^ 2 ↔ Qsf ∣ A + W * B := by
  have hcongr : Qsf ∣ (A ^ 2 + Polynomial.X * B ^ 2) + (A + W * B) ^ 2 := by
    rw [CharTwo.add_sq, mul_pow]
    have hrew : A ^ 2 + Polynomial.X * B ^ 2 + (A ^ 2 + W ^ 2 * B ^ 2) =
        (W ^ 2 + Polynomial.X) * B ^ 2 := by
      calc A ^ 2 + Polynomial.X * B ^ 2 + (A ^ 2 + W ^ 2 * B ^ 2)
          = (A ^ 2 + A ^ 2) + (W ^ 2 + Polynomial.X) * B ^ 2 := by ring
        _ = (W ^ 2 + Polynomial.X) * B ^ 2 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
    rw [hrew]; exact dvd_mul_of_dvd_left hW _
  have hiff_sq : Qsf ∣ A ^ 2 + Polynomial.X * B ^ 2 ↔ Qsf ∣ (A + W * B) ^ 2 := by
    constructor
    · intro h
      have h1 := dvd_add h hcongr
      have hrew : (A ^ 2 + Polynomial.X * B ^ 2) + ((A ^ 2 + Polynomial.X * B ^ 2) + (A + W * B) ^ 2) =
          (A + W * B) ^ 2 := by
        calc _ = ((A ^ 2 + Polynomial.X * B ^ 2) + (A ^ 2 + Polynomial.X * B ^ 2)) + (A + W * B) ^ 2 := by ring
          _ = (A + W * B) ^ 2 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
      rwa [hrew] at h1
    · intro h
      have h1 := dvd_add hcongr h
      have hrew : ((A ^ 2 + Polynomial.X * B ^ 2) + (A + W * B) ^ 2) + (A + W * B) ^ 2 =
          A ^ 2 + Polynomial.X * B ^ 2 := by
        calc _ = (A ^ 2 + Polynomial.X * B ^ 2) + ((A + W * B) ^ 2 + (A + W * B) ^ 2) := by ring
          _ = A ^ 2 + Polynomial.X * B ^ 2 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      rwa [hrew] at h1
  rw [hiff_sq]
  constructor
  · intro hsq
    have hMeq : Qsf = ∏ P ∈ Char2Chowla.Part17a.irredSupp Qsf, P := by
      conv_lhs => rw [Char2Chowla.Part17a.eq_prod_irredSupp hQsf_m.ne_zero]
      have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hQsf_m.ne_zero).mp hQsf
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have h1 := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
      have hle : Char2Chowla.Part17a.mult Qsf P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd P
      rw [show Char2Chowla.Part17a.mult Qsf P = 1 by omega, pow_one]
    rw [hMeq, Char2Chowla.Part17a.prod_primes_dvd_iff _ (fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP)]
    intro P hP
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hPQ : P ∣ Qsf := by rw [hMeq]; exact Finset.dvd_prod_of_mem (fun x => x) hP
    exact hPpr.dvd_of_dvd_pow (dvd_trans hPQ hsq)
  · intro h; exact dvd_pow h (by decide)

/-- **Lemma 1.1 (`ap_frob_coset_equiv`)**: for ANY monic `Q = S^2 * Q_sf` and any `a, F ∈ (ZMod 2)[X]`,
`Q ∣ (F - a)` iff `S ∣ (split1 F - split1 a)` and `Q_fn ∣ (split0 F - apShiftAstar Q hQ a (split1 F))`. -/
theorem ap_frob_coset_equiv {Q a F : (ZMod 2)[X]} (hQ : Q.Monic) :
    Q ∣ (F - a) ↔
      (sqPart Q hQ ∣ (Char2Chowla.Part5.split1 F - Char2Chowla.Part5.split1 a)) ∧
      (frobNormConductor Q hQ ∣ (Char2Chowla.Part5.split0 F - apShiftAstar Q hQ a (Char2Chowla.Part5.split1 F))) := by
  obtain ⟨hSm, hQsfm, hQsf_sqf, hQeq⟩ := sqPart_props Q hQ
  set S := sqPart Q hQ; set Qsf := sqfPart Q hQ; set W := sqrtXModSqf Q hQ
  set A := Char2Chowla.Part5.split0 F + Char2Chowla.Part5.split0 a
  set B := Char2Chowla.Part5.split1 F + Char2Chowla.Part5.split1 a
  have hFA : F - a = A ^ 2 + Polynomial.X * B ^ 2 := by
    rw [Char2Chowla.Part17c.char2_sub_eq_add]
    dsimp only [A, B]; rw [CharTwo.add_sq, CharTwo.add_sq]
    have hF := Char2Chowla.Part5.frobenius_split_exists F
    have ha := Char2Chowla.Part5.frobenius_split_exists a
    calc F + a = (Char2Chowla.Part5.split0 F ^ 2 + Polynomial.X * Char2Chowla.Part5.split1 F ^ 2) +
            (Char2Chowla.Part5.split0 a ^ 2 + Polynomial.X * Char2Chowla.Part5.split1 a ^ 2) := by rw [← hF, ← ha]
      _ = _ := by ring
  have hB_sub : Char2Chowla.Part5.split1 F - Char2Chowla.Part5.split1 a = B :=
    Char2Chowla.Part17c.char2_sub_eq_add _ _
  have hA_sub : Char2Chowla.Part5.split0 F - apShiftAstar Q hQ a (Char2Chowla.Part5.split1 F) = A + W * B := by
    unfold apShiftAstar
    rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]
    dsimp only [A, B, W]; ring
  rw [hFA, hB_sub, hA_sub]; unfold frobNormConductor
  conv_lhs => rw [hQeq]
  constructor
  · intro hQ_dvd
    have hS2 : S ^ 2 ∣ A ^ 2 + Polynomial.X * B ^ 2 := dvd_trans (dvd_mul_right _ _) hQ_dvd
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := (sq_dvd_frobNorm_iff S A B).mp hS2
    refine ⟨⟨b', hb'⟩, ?_⟩
    obtain ⟨t, ht⟩ := hQ_dvd
    have hred : A ^ 2 + Polynomial.X * B ^ 2 = S ^ 2 * (a' ^ 2 + Polynomial.X * b' ^ 2) := by
      rw [ha', hb']; ring
    have hQsf_dvd : Qsf ∣ a' ^ 2 + Polynomial.X * b' ^ 2 :=
      ⟨t, mul_left_cancel₀ (pow_ne_zero 2 hSm.ne_zero) (by rw [← hred, ht]; ring)⟩
    have hlin := (sqf_dvd_frobNorm_iff hQsfm hQsf_sqf (sqrtXModSqf_spec Q hQ) a' b').mp hQsf_dvd
    obtain ⟨q, hq⟩ := hlin
    exact ⟨q, by rw [ha', hb', show S * a' + W * (S * b') = S * (a' + W * b') by ring, hq]; ring⟩
  · rintro ⟨⟨b', hb'⟩, ⟨q, hq⟩⟩
    have hSA : S ∣ A := by
      have h1 : S ∣ A + W * B := dvd_trans (dvd_mul_right S Qsf) ⟨q, hq⟩
      have h2 : S ∣ W * B := ⟨W * b', by rw [hb']; ring⟩
      have h3 := dvd_add h1 h2
      have hrew : (A + W * B) + W * B = A := by
        calc _ = A + (W * B + W * B) := by ring
          _ = A := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      rwa [hrew] at h3
    obtain ⟨a', ha'⟩ := hSA
    have hlin : Qsf ∣ a' + W * b' :=
      ⟨q, mul_left_cancel₀ hSm.ne_zero (by
        calc S * (a' + W * b') = A + W * B := by rw [ha', hb']; ring
          _ = S * Qsf * q := hq
          _ = S * (Qsf * q) := by ring)⟩
    obtain ⟨t, ht⟩ := (sqf_dvd_frobNorm_iff hQsfm hQsf_sqf (sqrtXModSqf_spec Q hQ) a' b').mpr hlin
    exact ⟨t, by rw [ha', hb', show (S * a') ^ 2 + Polynomial.X * (S * b') ^ 2 =
      S ^ 2 * (a' ^ 2 + Polynomial.X * b' ^ 2) by ring, ht]; ring⟩

/-! ## §3. Injective Fourier Completion Inside `Y_FN(Q_fn)` (`Lemma 1.2`) -/

/-- **Lemma 1.2 (`ap_fourier_completion_injective`)**: if `IsCoprime Qfn Qstar` and
`α + β ≤ deg Qfn + 2 * deg Qstar`, then the reduction map `π_{Q*}` is injective on `Y_FN(Q_fn)`. -/
theorem ap_fourier_completion_injective {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {Qfn Qstar : (ZMod 2)[X]} (hQfn : Qfn.Monic) (hQst : Qstar.Monic)
    (hcpr : IsCoprime Qfn Qstar)
    (hQfn_le : Qfn.natDegree ≤ α + β)
    (hdeg : α + β - Qfn.natDegree ≤ 2 * Qstar.natDegree)
    {δ : (ZMod 2)[X] × (ZMod 2)[X]} (hmem : δ ∈ frobNormSubspace α β Qfn)
    (hker : Qstar ∣ δ.1 ∧ Qstar ∣ δ.2) : δ = (0, 0) := by
  have ⟨hsub, hQfn_dvd⟩ := (mem_frobNormSubspace_iff hbal hQfn hQfn_le δ).mp hmem
  have hQst2_dvd : Qstar ^ 2 ∣ frobNormMap δ := (sq_dvd_frobNorm_iff Qstar δ.1 δ.2).mpr hker
  have hprod_dvd : Qfn * Qstar ^ 2 ∣ frobNormMap δ := (hcpr.pow_right (n := 2)).mul_dvd hQfn_dvd hQst2_dvd
  have hzero : frobNormMap δ = 0 := by
    by_contra hne
    have hlt := Polynomial.mem_degreeLT.mp ((mem_subBox_zero_iff_frobNormMap_mem hbal δ).mp hsub)
    rw [Polynomial.degree_eq_natDegree hne] at hlt
    have hnat_lt : (frobNormMap δ).natDegree < α + β := WithBot.coe_lt_coe.mp hlt
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hne
    rw [Polynomial.natDegree_mul hQfn.ne_zero (pow_ne_zero 2 hQst.ne_zero),
      Polynomial.natDegree_pow] at hle
    omega
  exact frobNormMap_injective (hzero.trans frobNormMap_zero.symm)

end Char2Chowla.Part25c1
