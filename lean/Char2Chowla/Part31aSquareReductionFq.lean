import Char2Chowla.Part29dQuadrantExp2AssemblyFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Part 31a: Global Liouville Square-Divisor Decomposition, CRT Tuple Multiplicity,
-- and Three-Region Cutoff Reduction over every finite field K of characteristic 2.

namespace Char2Chowla.Part31a

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27b2D
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The polynomial Liouville function over K[X]: `(-1)^{Omega(F)}` for `F != 0`, and `0` for `F = 0`. -/
noncomputable def lamK (F : K[X]) : ℤ :=
  if F = 0 then 0 else (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card

omit [Fintype K] [CharP K 2] in
theorem lamK_zero : lamK (0 : K[X]) = 0 := by
  simp [lamK]

omit [Fintype K] [CharP K 2] in
theorem lamK_one : lamK (1 : K[X]) = 1 := by
  simp [lamK]

omit [Fintype K] [CharP K 2] in
theorem lamK_mul (f g : K[X]) : lamK (f * g) = lamK f * lamK g := by
  by_cases hf : f = 0
  · simp [hf, lamK]
  · by_cases hg : g = 0
    · simp [hg, lamK]
    · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
      unfold lamK
      simp only [hfg, hf, hg, ↓reduceIte,
        UniqueFactorizationMonoid.normalizedFactors_mul hf hg,
        Multiset.card_add, pow_add]

omit [Fintype K] [CharP K 2] in
theorem abs_lamK_of_ne_zero {f : K[X]} (hf : f ≠ 0) : |lamK f| = 1 := by
  unfold lamK
  simp only [hf, ↓reduceIte, abs_pow, abs_neg, abs_one, one_pow]

omit [Fintype K] [CharP K 2] in
theorem abs_lamK_le_one (f : K[X]) : |lamK f| ≤ 1 := by
  by_cases hf : f = 0
  · simp [hf, lamK]
  · rw [abs_lamK_of_ne_zero hf]

omit [Fintype K] [CharP K 2] in
theorem lamK_mul_sq {d g : K[X]} (hd : d ≠ 0) : lamK (d ^ 2 * g) = lamK g := by
  rw [lamK_mul, sq, lamK_mul]
  have h1 : lamK d * lamK d = 1 := by
    have hsq : (lamK d) ^ 2 = 1 := by
      rw [← sq_abs, abs_lamK_of_ne_zero hd, one_pow]
    simpa [sq] using hsq
  rw [h1, one_mul]

omit [Fintype K] [CharP K 2] in
theorem lamK_eq_muK_of_squarefree {f : K[X]} (hsq : Squarefree f) :
    lamK f = muK f := by
  have hf : f ≠ 0 := hsq.ne_zero
  unfold lamK muK
  simp only [hf, hsq, ↓reduceIte]

omit [Fintype K] [CharP K 2] in
theorem multK_mul {A B P : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    multK (A * B) P = multK A P + multK B P := by
  unfold multK
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hA hB, Multiset.count_add]

omit [Fintype K] [CharP K 2] in
theorem multK_pow {A P : K[X]} (hA : A ≠ 0) (k : ℕ) :
    multK (A ^ k) P = k * multK A P := by
  induction k with
  | zero => simp [multK]
  | succ k ih =>
    rw [pow_succ, multK_mul (pow_ne_zero k hA) hA, ih]
    ring

omit [Fintype K] [CharP K 2] in
theorem multK_monic_prime_self {P : K[X]} (hPm : P.Monic) (hPr : Prime P) :
    multK P P = 1 := by
  have h1 : 1 ≤ multK P P := (dvd_iff_multK_pos hPm hPr hPm.ne_zero).mp dvd_rfl
  have h2 : multK P P ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hd : P ^ 2 ∣ P := (pow_dvd_iff_multK_le hPm hPr hPm.ne_zero 2).mpr hgt
    obtain ⟨c, hc⟩ := hd
    have hmul : P * 1 = P * (P * c) := by rw [mul_one, ← mul_assoc, ← sq]; exact hc
    have hPc : P * c = 1 := mul_left_cancel₀ hPm.ne_zero hmul.symm
    exact hPr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, hPc⟩)
  omega

omit [Fintype K] [CharP K 2] in
theorem multK_finset_prod_prime_pows (s : Finset K[X]) (e : K[X] → ℕ)
    (hmon : ∀ Q ∈ s, Q.Monic) (hpr : ∀ Q ∈ s, Prime Q)
    {P : K[X]} (hPm : P.Monic) (hPr : Prime P) :
    multK (∏ Q ∈ s, Q ^ e Q) P = if P ∈ s then e P else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [multK]
  | insert a s ha ih =>
    have ham := hmon a (Finset.mem_insert_self _ _)
    have hapr := hpr a (Finset.mem_insert_self _ _)
    have hsmon : ∀ Q ∈ s, Q.Monic := fun Q hQ => hmon Q (Finset.mem_insert_of_mem hQ)
    have hspr : ∀ Q ∈ s, Prime Q := fun Q hQ => hpr Q (Finset.mem_insert_of_mem hQ)
    have hs0 : (∏ Q ∈ s, Q ^ e Q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun Q hQ => pow_ne_zero _ (hspr Q hQ).ne_zero)
    rw [Finset.prod_insert ha, multK_mul (pow_ne_zero _ hapr.ne_zero) hs0,
      multK_pow hapr.ne_zero, ih hsmon hspr]
    by_cases hPa : P = a
    · subst hPa
      rw [multK_monic_prime_self hPm hPr, mul_one, ite_eq_right ha, ite_eq_left (Finset.mem_insert_self _ _), add_zero]
    · have h0 : multK a P = 0 := by
        by_contra hne0
        have hd : P ∣ a := (dvd_iff_multK_pos hPm hPr hapr.ne_zero).mpr (Nat.pos_of_ne_zero hne0)
        exact hPa (monic_prime_dvd_prime_eq hPm ham hPr hapr hd)
      rw [h0, mul_zero, zero_add]
      simp [hPa]

omit [Fintype K] [CharP K 2] in
theorem dvd_of_forall_multK_le {A B : K[X]} (hA : A.Monic) (hB : B ≠ 0)
    (h : ∀ P : K[X], P.Monic → Prime P → multK A P ≤ multK B P) : A ∣ B := by
  rw [monic_eq_prod_irredSuppK hA]
  have hprod : ∀ s : Finset K[X], (∀ P ∈ s, P.Monic ∧ Prime P) →
      (∀ P ∈ s, P ^ multK A P ∣ B) → (∏ P ∈ s, P ^ multK A P) ∣ B := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert P t hPt ih =>
      intro hprs hall; rw [Finset.prod_insert hPt]
      have hPmp := hprs P (Finset.mem_insert_self _ _)
      have hcop : IsCoprime (P ^ multK A P) (∏ Q ∈ t, Q ^ multK A Q) :=
        IsCoprime.prod_right (fun Q hQt => by
          have hQmp := hprs Q (Finset.mem_insert_of_mem hQt)
          refine (hPmp.2.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)).pow
          exact hPt ((monic_prime_dvd_prime_eq hPmp.1 hQmp.1 hPmp.2 hQmp.2 hd) ▸ hQt))
      exact hcop.mul_dvd (hall P (Finset.mem_insert_self _ _))
        (ih (fun Q hQ => hprs Q (Finset.mem_insert_of_mem hQ))
          (fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ)))
  refine hprod _ (fun P hP => ⟨monic_of_mem_irredSuppK hP, prime_of_mem_irredSuppK hP⟩)
    (fun P hP => ?_)
  exact (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hP) hB _).mpr
    (h P (monic_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hP))

omit [Fintype K] [CharP K 2] in
theorem eq_of_monic_forall_multK_eq {A B : K[X]} (hA : A.Monic) (hB : B.Monic)
    (h : ∀ P : K[X], P.Monic → Prime P → multK A P = multK B P) : A = B := by
  have h1 : A ∣ B := dvd_of_forall_multK_le hA hB.ne_zero (fun P hPm hPr => le_of_eq (h P hPm hPr))
  have h2 : B ∣ A := dvd_of_forall_multK_le hB hA.ne_zero (fun P hPm hPr => le_of_eq (h P hPm hPr).symm)
  exact associated_eq_of_monic hA hB (associated_of_dvd_dvd h1 h2)

/-- Square part `S` in the unique monic factorization `f = S^2 * G` with `G` squarefree. -/
noncomputable def sqPartK (f : K[X]) : K[X] :=
  ∏ P ∈ irredSuppK f, P ^ (multK f P / 2)

/-- Squarefree core `G` in the unique monic factorization `f = S^2 * G`. -/
noncomputable def sqfCoreK (f : K[X]) : K[X] :=
  ∏ P ∈ (irredSuppK f).filter (fun P => Odd (multK f P)), P

omit [Fintype K] [CharP K 2] in
theorem sqPartK_props {f : K[X]} (hf : f.Monic) :
    (sqPartK f).Monic ∧ (sqfCoreK f).Monic ∧ Squarefree (sqfCoreK f) ∧
      f = (sqPartK f) ^ 2 * sqfCoreK f := by
  have hSm : (sqPartK f).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ hP => (monic_of_mem_irredSuppK hP).pow _)
  have hGm : (sqfCoreK f).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
  have hGsqf : Squarefree (sqfCoreK f) := by
    unfold sqfCoreK
    have hgen : ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ Prime P) → Squarefree (∏ P ∈ S, P) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.prod_empty]; exact squarefree_one
      | insert a s ha ih =>
        intro hS; rw [Finset.prod_insert ha]
        have haP := hS a (Finset.mem_insert_self a s)
        have hsP : ∀ P ∈ s, P.Monic ∧ Prime P := fun P hP => hS P (Finset.mem_insert_of_mem hP)
        have hcop : IsCoprime a (∏ P ∈ s, P) :=
          IsCoprime.prod_right (fun P hP => haP.2.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
            ha ((monic_prime_dvd_prime_eq haP.1 (hsP P hP).1 haP.2 (hsP P hP).2 hd) ▸ hP)))
        intro x hx
        by_contra hnu
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, zero_mul, zero_dvd_iff] at hx
          have hne : a * ∏ P ∈ s, P ≠ 0 :=
            mul_ne_zero haP.1.ne_zero (Finset.prod_ne_zero_iff.mpr (fun P hP => (hsP P hP).1.ne_zero))
          exact hne hx
        obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
        have hp_pr : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        have hp2 : p * p ∣ a * ∏ P ∈ s, P := dvd_trans (mul_dvd_mul hp_dvd hp_dvd) hx
        rcases hp_pr.dvd_or_dvd (dvd_trans (dvd_mul_right p p) hp2) with hpa | hpb
        · have hnotb : ¬ p ∣ ∏ P ∈ s, P := fun hpb => hp_irr.not_isUnit (hcop.isUnit_of_dvd' hpa hpb)
          have hcop_pb : IsCoprime p (∏ P ∈ s, P) := hp_irr.coprime_iff_not_dvd.mpr hnotb
          exact hp_irr.not_isUnit (haP.2.irreducible.squarefree p ((hcop_pb.mul_left hcop_pb).dvd_of_dvd_mul_right hp2))
        · have hnota : ¬ p ∣ a := fun hpa => hp_irr.not_isUnit (hcop.isUnit_of_dvd' hpa hpb)
          have hcop_pa : IsCoprime p a := hp_irr.coprime_iff_not_dvd.mpr hnota
          exact hp_irr.not_isUnit (ih hsP p ((hcop_pa.mul_left hcop_pa).dvd_of_dvd_mul_left hp2))
    exact hgen _ (fun P hP =>
      ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1,
       prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1⟩)
  have hfac : f = (sqPartK f) ^ 2 * sqfCoreK f := by
    refine eq_of_monic_forall_multK_eq hf ((hSm.pow 2).mul hGm) (fun P hPm hPr => ?_)
    rw [multK_mul (hSm.pow 2).ne_zero hGm.ne_zero, multK_pow hSm.ne_zero]
    unfold sqPartK sqfCoreK
    rw [multK_finset_prod_prime_pows _ _ (fun _ h => monic_of_mem_irredSuppK h)
      (fun _ h => prime_of_mem_irredSuppK h) hPm hPr]
    have hG_pow : (∏ Q ∈ (irredSuppK f).filter (fun Q => Odd (multK f Q)), Q) =
        ∏ Q ∈ (irredSuppK f).filter (fun Q => Odd (multK f Q)), Q ^ 1 :=
      Finset.prod_congr rfl (fun _ _ => (pow_one _).symm)
    rw [hG_pow, multK_finset_prod_prime_pows _ _
      (fun _ h => monic_of_mem_irredSuppK (Finset.mem_filter.mp h).1)
      (fun _ h => prime_of_mem_irredSuppK (Finset.mem_filter.mp h).1) hPm hPr]
    by_cases hmem : P ∈ irredSuppK f
    · rw [ite_eq_left hmem]
      by_cases hodd : Odd (multK f P)
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hmem, hodd⟩)]
        rcases hodd with ⟨t, ht⟩; omega
      · have hnot : P ∉ (irredSuppK f).filter (fun Q => Odd (multK f Q)) :=
          fun h => hodd (Finset.mem_filter.mp h).2
        rw [ite_eq_right hnot]
        rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩; omega
    · have hnot : P ∉ (irredSuppK f).filter (fun Q => Odd (multK f Q)) :=
        fun h => hmem (Finset.mem_filter.mp h).1
      rw [ite_eq_right hmem, ite_eq_right hnot]
      have h0 : multK f P = 0 := Multiset.count_eq_zero.mpr (fun h => hmem (Multiset.mem_toFinset.mpr h))
      omega
  exact ⟨hSm, hGm, hGsqf, hfac⟩

omit [Fintype K] [CharP K 2] in
theorem sq_mul_sqf_unique_K {f S₁ G₁ S₂ G₂ : K[X]}
    (hS₁ : S₁.Monic) (hG₁ : G₁.Monic) (hsqf₁ : Squarefree G₁) (hf₁ : f = S₁ ^ 2 * G₁)
    (hS₂ : S₂.Monic) (hG₂ : G₂.Monic) (hsqf₂ : Squarefree G₂) (hf₂ : f = S₂ ^ 2 * G₂) :
    S₁ = S₂ ∧ G₁ = G₂ := by
  have hG_le1 : ∀ {G : K[X]}, Squarefree G → ∀ P : K[X], P.Monic → Prime P → multK G P ≤ 1 := by
    intro G hsq P hPm hPr
    by_contra hgt; push Not at hgt
    have h2 : P ^ 2 ∣ G := (pow_dvd_iff_multK_le hPm hPr hsq.ne_zero 2).mpr hgt
    exact hPr.not_isUnit (hsq P (by simpa [sq] using h2))
  have hS_eq : S₁ = S₂ := by
    refine eq_of_monic_forall_multK_eq hS₁ hS₂ (fun P hPm hPr => ?_)
    have hm : multK (S₁ ^ 2 * G₁) P = multK (S₂ ^ 2 * G₂) P := by rw [← hf₁, ← hf₂]
    rw [multK_mul (hS₁.pow 2).ne_zero hG₁.ne_zero, multK_pow hS₁.ne_zero,
      multK_mul (hS₂.pow 2).ne_zero hG₂.ne_zero, multK_pow hS₂.ne_zero] at hm
    have h1 := hG_le1 hsqf₁ P hPm hPr
    have h2 := hG_le1 hsqf₂ P hPm hPr
    omega
  refine ⟨hS_eq, ?_⟩
  subst hS_eq
  exact mul_left_cancel₀ (hS₁.pow 2).ne_zero (hf₁.symm.trans hf₂)

omit [Fintype K] [CharP K 2] in
theorem lamK_eq_muK_sqfCoreK {f : K[X]} (hf : f.Monic) :
    lamK f = muK (sqfCoreK f) := by
  obtain ⟨hSm, _, hsqf, hfac⟩ := sqPartK_props hf
  conv_lhs => rw [hfac]
  rw [lamK_mul_sq hSm.ne_zero, lamK_eq_muK_of_squarefree hsqf]

/-- Monic polynomials over K of degree `≤ N` as a finset. -/
noncomputable def monicDegLeFinsetK (K : Type*) [Field K] [Fintype K] (N : ℕ) : Finset K[X] :=
  (Finset.range (N + 1)).biUnion (fun j =>
    letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
    (Finset.univ : Finset (MonicDegK K j)).image Subtype.val)

omit [CharP K 2] in
theorem mem_monicDegLeFinsetK {N : ℕ} {d : K[X]} :
    d ∈ monicDegLeFinsetK K N ↔ d.Monic ∧ d.natDegree ≤ N := by
  unfold monicDegLeFinsetK
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, ⟨p, hpm, hpd⟩, hp⟩
    change p = d at hp; subst hp
    exact ⟨hpm, by omega⟩
  · rintro ⟨hdm, hdd⟩
    exact ⟨d.natDegree, by omega, ⟨d, hdm, rfl⟩, rfl⟩

omit [CharP K 2] in
theorem lamK_eq_sum_sqDiv_K {f : K[X]} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree / 2 ≤ N) :
    lamK f = ∑ d ∈ monicDegLeFinsetK K N, if d ^ 2 ∣ f then muK (f /ₘ d ^ 2) else 0 := by
  obtain ⟨hSm, hGm, hGsqf, hfac⟩ := sqPartK_props hf
  set S := sqPartK f
  have hSdeg : S.natDegree ≤ N := by
    have h1 := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_mul (hSm.pow 2).ne_zero hGm.ne_zero, hSm.natDegree_pow] at h1
    omega
  have hSmem : S ∈ monicDegLeFinsetK K N := mem_monicDegLeFinsetK.mpr ⟨hSm, hSdeg⟩
  rw [Finset.sum_eq_single S]
  · have hS2 : S ^ 2 ∣ f := ⟨sqfCoreK f, hfac⟩
    rw [ite_eq_left hS2]
    have hq : f /ₘ S ^ 2 = sqfCoreK f := by
      conv_lhs => rw [hfac]
      exact Polynomial.mul_divByMonic_cancel_left (sqfCoreK f) (hSm.pow 2)
    rw [hq, lamK_eq_muK_sqfCoreK hf]
  · intro d hd hne
    have hdm : d.Monic := (mem_monicDegLeFinsetK.mp hd).1
    by_cases hd2 : d ^ 2 ∣ f
    · rw [ite_eq_left hd2]
      by_cases hsq : Squarefree (f /ₘ d ^ 2)
      · exfalso
        have hdiv := Polynomial.modByMonic_add_div f (d ^ 2)
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hdm.pow 2)).mpr hd2, zero_add] at hdiv
        have hqm : (f /ₘ d ^ 2).Monic := by
          have hl := congrArg Polynomial.leadingCoeff hdiv
          rw [Polynomial.leadingCoeff_mul, (hdm.pow 2).leadingCoeff, one_mul, hf.leadingCoeff] at hl
          exact hl
        have huniq := sq_mul_sqf_unique_K hdm hqm hsq hdiv.symm hSm hGm hGsqf hfac
        exact hne huniq.1
      · exact muK_of_not_squarefree hsq
    · rw [ite_eq_right hd2]
  · intro hnot; exact absurd hSmem hnot

/-! ## §2. Monic Tuple LCM `tupleLcmK` & CRT Compatibility -/

/-- Prime-power monic least common multiple `D = lcm_{i : Fin L} d_i` over `K[X]`. -/
noncomputable def tupleLcmK {L : ℕ} (d : Fin L → K[X]) : K[X] :=
  ∏ P ∈ (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSuppK (d i)),
    P ^ ((Finset.univ : Finset (Fin L)).sup (fun i => multK (d i) P))

omit [Fintype K] [CharP K 2] in
theorem tupleLcmK_monic {L : ℕ} (d : Fin L → K[X]) : (tupleLcmK d).Monic := by
  unfold tupleLcmK
  refine Polynomial.monic_prod_of_monic _ _ (fun P hP => ?_)
  obtain ⟨_, _, hPi⟩ := Finset.mem_biUnion.mp hP
  exact (monic_of_mem_irredSuppK hPi).pow _

omit [Fintype K] [CharP K 2] in
theorem multK_tupleLcmK {L : ℕ} {d : Fin L → K[X]} {P : K[X]} (hPm : P.Monic) (hPr : Prime P) :
    multK (tupleLcmK d) P = (Finset.univ : Finset (Fin L)).sup (fun i => multK (d i) P) := by
  unfold tupleLcmK
  have hmon : ∀ Q ∈ (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSuppK (d i)), Q.Monic := by
    intro Q hQ; obtain ⟨_, _, hQi⟩ := Finset.mem_biUnion.mp hQ; exact monic_of_mem_irredSuppK hQi
  have hpr : ∀ Q ∈ (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSuppK (d i)), Prime Q := by
    intro Q hQ; obtain ⟨_, _, hQi⟩ := Finset.mem_biUnion.mp hQ; exact prime_of_mem_irredSuppK hQi
  rw [multK_finset_prod_prime_pows _ _ hmon hpr hPm hPr]
  split_ifs with hmem
  · rfl
  · symm
    refine Nat.eq_zero_of_le_zero (Finset.sup_le (fun i _ => ?_))
    have h0 : multK (d i) P = 0 := by
      by_contra hpos
      exact hmem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos))⟩)
    omega

omit [Fintype K] [CharP K 2] in
theorem dvd_tupleLcmK {L : ℕ} {d : Fin L → K[X]} (hd : ∀ i, (d i).Monic) (i : Fin L) :
    d i ∣ tupleLcmK d := by
  refine dvd_of_forall_multK_le (hd i) (tupleLcmK_monic d).ne_zero (fun P hPm hPr => ?_)
  rw [multK_tupleLcmK hPm hPr]
  exact Finset.le_sup (f := fun j => multK (d j) P) (Finset.mem_univ i)

omit [Fintype K] [CharP K 2] in
theorem tupleLcmK_sq_dvd_iff {L : ℕ} {d : Fin L → K[X]} (hd : ∀ i, (d i).Monic) {M : K[X]} :
    (tupleLcmK d) ^ 2 ∣ M ↔ ∀ i, (d i) ^ 2 ∣ M := by
  constructor
  · intro h i; exact dvd_trans (pow_dvd_pow_of_dvd (dvd_tupleLcmK hd i) 2) h
  · intro hall
    by_cases hM : M = 0
    · rw [hM]; exact dvd_zero _
    · refine dvd_of_forall_multK_le ((tupleLcmK_monic d).pow 2) hM (fun P hPm hPr => ?_)
      rw [multK_pow (tupleLcmK_monic d).ne_zero, multK_tupleLcmK hPm hPr]
      have hle : ∀ i : Fin L, 2 * multK (d i) P ≤ multK M P := fun i => by
        have h1 : multK ((d i) ^ 2) P = 2 * multK (d i) P := multK_pow (hd i).ne_zero 2
        have h2 : P ^ (2 * multK (d i) P) ∣ (d i) ^ 2 :=
          (pow_dvd_iff_multK_le hPm hPr ((hd i).pow 2).ne_zero _).mpr (le_of_eq h1.symm)
        exact (pow_dvd_iff_multK_le hPm hPr hM _).mp (dvd_trans h2 (hall i))
      by_cases hL : L = 0
      · subst hL; simp
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L))
          (fun i => multK (d i) P) ⟨⟨0, Nat.pos_of_ne_zero hL⟩, Finset.mem_univ _⟩
        have hseq : (Finset.univ : Finset (Fin L)).sup (fun i => multK (d i) P) = multK (d i₀) P :=
          le_antisymm (Finset.sup_le (fun i _ => hi₀ i (Finset.mem_univ i)))
            (Finset.le_sup (f := fun i => multK (d i) P) (Finset.mem_univ i₀))
        rw [hseq]; exact hle i₀

/-- A monic tuple `d : Fin L → K[X]` is compatible with shifts `h` iff the system
`(d i)^2 ∣ r + h i` admits a common solution `r ∈ K[X]`. -/
def isCompatibleTupleK {L : ℕ} (h : Fin L → K[X]) (d : Fin L → K[X]) : Prop :=
  (∀ i, (d i).Monic) ∧ ∃ r : K[X], ∀ i, (d i) ^ 2 ∣ r + h i

omit [Fintype K] in
theorem compatible_class_iff_K {L : ℕ} {h d : Fin L → K[X]} (hd : ∀ i, (d i).Monic)
    {r : K[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i) (F : K[X]) :
    (∀ i, (d i) ^ 2 ∣ F + h i) ↔ (tupleLcmK d) ^ 2 ∣ F - r := by
  rw [tupleLcmK_sq_dvd_iff hd]
  refine forall_congr' (fun i => ?_)
  rw [sub_eq_add_polyK]
  constructor
  · intro hF
    have hsum : F + r = (F + h i) + (r + h i) := by
      calc F + r = F + r + (h i + h i) := by rw [add_self_polyK, add_zero]
        _ = _ := by ring
    rw [hsum]; exact dvd_add hF (hr i)
  · intro hFr
    have hsum : F + h i = (F + r) + (r + h i) := by
      calc F + h i = F + h i + (r + r) := by rw [add_self_polyK, add_zero]
        _ = _ := by ring
    rw [hsum]; exact dvd_add hFr (hr i)

/-- Pairwise overlap degree budget `B(h) = ∑_{i < j} ⌊deg(h i + h j) / 2⌋`. -/
noncomputable def pairOverlapBudgetK {L : ℕ} (h : Fin L → K[X]) : ℕ :=
  ∑ p ∈ ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2),
    (h p.1 + h p.2).natDegree / 2

omit [Fintype K] [CharP K 2] in
private theorem natDegree_eq_sum_irredSuppK_multK {A : K[X]} (hA : A.Monic) :
    A.natDegree = ∑ P ∈ irredSuppK A, multK A P * P.natDegree := by
  conv_lhs => rw [monic_eq_prod_irredSuppK hA]
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => (monic_of_mem_irredSuppK hP).pow _)]
  exact Finset.sum_congr rfl (fun P hP => (monic_of_mem_irredSuppK hP).natDegree_pow _)

private theorem sum_sub_sup_le_sum_min_K {L : ℕ} (a : Fin L → ℕ) :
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
      dsimp only [emb]; split_ifs with hlt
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
      dsimp only [emb]; split_ifs
      · exact (min_eq_left hle).symm
      · exact (min_eq_right hle).symm
    calc ∑ i ∈ Finset.univ.erase i₀, a i
        = ∑ i ∈ Finset.univ.erase i₀, min (a (emb i).1) (a (emb i).2) := Finset.sum_congr rfl hval
      _ = ∑ p ∈ (Finset.univ.erase i₀).image emb, min (a p.1) (a p.2) :=
          (Finset.sum_image (f := fun p : Fin L × Fin L => min (a p.1) (a p.2)) hinj).symm
      _ ≤ ∑ p ∈ Pairs, min (a p.1) (a p.2) := Finset.sum_le_sum_of_subset himg

omit [Fintype K] [CharP K 2] in
theorem natDegree_tupleLcmK_le_sum {L : ℕ} {d : Fin L → K[X]} (hd : ∀ i, (d i).Monic) :
    (tupleLcmK d).natDegree ≤ ∑ i : Fin L, (d i).natDegree := by
  set S := (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSuppK (d i))
  have hmon : ∀ P ∈ S, P.Monic := fun P hP => by
    obtain ⟨_, _, hPi⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK hPi
  have hDdeg : (tupleLcmK d).natDegree =
      ∑ P ∈ S, ((Finset.univ : Finset (Fin L)).sup (fun i => multK (d i) P)) * P.natDegree := by
    unfold tupleLcmK
    rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (hmon P hP).pow _)]
    exact Finset.sum_congr rfl (fun P hP => (hmon P hP).natDegree_pow _)
  have hdi_deg : ∀ i : Fin L, (d i).natDegree = ∑ P ∈ S, multK (d i) P * P.natDegree := fun i => by
    rw [natDegree_eq_sum_irredSuppK_multK (hd i)]
    refine Finset.sum_subset (fun P hP => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hP⟩)
      (fun P _ hnot => ?_)
    have h0 : multK (d i) P = 0 := Multiset.count_eq_zero.mpr (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
    simp [h0]
  rw [hDdeg]; simp_rw [hdi_deg]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun P _ => ?_)
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  exact Finset.sup_le (fun i _ => Finset.single_le_sum (f := fun j => multK (d j) P)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

omit [Fintype K] in
theorem sum_deg_le_lcm_deg_add_budget_K {L : ℕ} {h d : Fin L → K[X]}
    (hinj : Function.Injective h) (hcomp : isCompatibleTupleK h d) :
    (∑ i : Fin L, (d i).natDegree) ≤ (tupleLcmK d).natDegree + pairOverlapBudgetK h := by
  obtain ⟨hd, r, hr⟩ := hcomp
  set S := (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSuppK (d i))
  have hmon : ∀ P ∈ S, P.Monic := fun P hP => by
    obtain ⟨_, _, hPi⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK hPi
  have hpr : ∀ P ∈ S, Prime P := fun P hP => by
    obtain ⟨_, _, hPi⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK hPi
  have hDdeg : (tupleLcmK d).natDegree =
      ∑ P ∈ S, ((Finset.univ : Finset (Fin L)).sup (fun i => multK (d i) P)) * P.natDegree := by
    unfold tupleLcmK
    rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (hmon P hP).pow _)]
    exact Finset.sum_congr rfl (fun P hP => (hmon P hP).natDegree_pow _)
  have hdi_deg : ∀ i : Fin L, (d i).natDegree = ∑ P ∈ S, multK (d i) P * P.natDegree := fun i => by
    rw [natDegree_eq_sum_irredSuppK_multK (hd i)]
    refine Finset.sum_subset (fun P hP => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hP⟩)
      (fun P _ hnot => ?_)
    have h0 : multK (d i) P = 0 := Multiset.count_eq_zero.mpr (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
    simp [h0]
  set Pairs := ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  have hpair_le : ∀ p ∈ Pairs,
      (∑ P ∈ S, min (multK (d p.1) P) (multK (d p.2) P) * P.natDegree) ≤ (h p.1 + h p.2).natDegree / 2 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : h p.1 + h p.2 ≠ 0 := fun h0 =>
      (ne_of_lt hlt) (hinj (add_eq_zero_iff_eq_polyK.mp h0))
    set G := ∏ P ∈ S, P ^ min (multK (d p.1) P) (multK (d p.2) P)
    have hGm : G.Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => (hmon P hP).pow _)
    have hGdeg : G.natDegree = ∑ P ∈ S, min (multK (d p.1) P) (multK (d p.2) P) * P.natDegree := by
      dsimp only [G]
      rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (hmon P hP).pow _)]
      exact Finset.sum_congr rfl (fun P hP => (hmon P hP).natDegree_pow _)
    have hGd1 : G ∣ d p.1 := dvd_of_forall_multK_le hGm (hd p.1).ne_zero (fun P hPm hPr => by
      dsimp only [G]; rw [multK_finset_prod_prime_pows S _ hmon hpr hPm hPr]; split_ifs
      · exact min_le_left _ _
      · exact Nat.zero_le _)
    have hGd2 : G ∣ d p.2 := dvd_of_forall_multK_le hGm (hd p.2).ne_zero (fun P hPm hPr => by
      dsimp only [G]; rw [multK_finset_prod_prime_pows S _ hmon hpr hPm hPr]; split_ifs
      · exact min_le_right _ _
      · exact Nat.zero_le _)
    have hG2h : G ^ 2 ∣ h p.1 + h p.2 := by
      have hsum : h p.1 + h p.2 = (r + h p.1) + (r + h p.2) := by
        calc h p.1 + h p.2 = (r + r) + (h p.1 + h p.2) := by rw [add_self_polyK, zero_add]
          _ = _ := by ring
      rw [hsum]
      exact dvd_add (dvd_trans (pow_dvd_pow_of_dvd hGd1 2) (hr p.1))
        (dvd_trans (pow_dvd_pow_of_dvd hGd2 2) (hr p.2))
    have hdeg_le := Polynomial.natDegree_le_of_dvd hG2h hne
    rw [hGm.natDegree_pow, hGdeg] at hdeg_le
    omega
  simp_rw [hdi_deg]; rw [Finset.sum_comm, hDdeg]
  calc ∑ P ∈ S, ∑ i : Fin L, multK (d i) P * P.natDegree
      ≤ ∑ P ∈ S, (((Finset.univ : Finset (Fin L)).sup (fun i => multK (d i) P)) * P.natDegree +
          ∑ p ∈ Pairs, min (multK (d p.1) P) (multK (d p.2) P) * P.natDegree) := by
        refine Finset.sum_le_sum (fun P _ => ?_)
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
        exact Nat.mul_le_mul_right _ (sum_sub_sup_le_sum_min_K (fun i => multK (d i) P))
    _ = (∑ P ∈ S, ((Finset.univ : Finset (Fin L)).sup (fun i => multK (d i) P)) * P.natDegree) +
          ∑ p ∈ Pairs, ∑ P ∈ S, min (multK (d p.1) P) (multK (d p.2) P) * P.natDegree := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum hpair_le) _

/-- Box of all monic `L`-tuples `d : Fin L → K[X]` with `deg(d i) ≤ N` for all `i`. -/
noncomputable def tupleBoxFinsetK (K : Type*) [Field K] [Fintype K] (L N : ℕ) :
    Finset (Fin L → K[X]) :=
  Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K N)

omit [CharP K 2] in
theorem mem_tupleBoxFinsetK {L N : ℕ} {d : Fin L → K[X]} :
    d ∈ tupleBoxFinsetK K L N ↔ ∀ i, (d i).Monic ∧ (d i).natDegree ≤ N := by
  unfold tupleBoxFinsetK
  simp only [Fintype.mem_piFinset, mem_monicDegLeFinsetK]

/-- Finset of all compatible `L`-tuples `d` with `deg(tupleLcmK d) = k`. -/
noncomputable def compatTupleFinsetK {L : ℕ} (h : Fin L → K[X]) (k : ℕ) :
    Finset (Fin L → K[X]) :=
  (tupleBoxFinsetK K L (k + pairOverlapBudgetK h)).filter
    (fun d => isCompatibleTupleK h d ∧ (tupleLcmK d).natDegree = k)

theorem mem_compatTupleFinsetK {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {k : ℕ} {d : Fin L → K[X]} :
    d ∈ compatTupleFinsetK h k ↔ isCompatibleTupleK h d ∧ (tupleLcmK d).natDegree = k := by
  unfold compatTupleFinsetK
  rw [Finset.mem_filter, mem_tupleBoxFinsetK]
  constructor
  · exact fun ⟨_, h2⟩ => h2
  · rintro ⟨hcomp, hdeg⟩
    refine ⟨fun i => ⟨hcomp.1 i, ?_⟩, hcomp, hdeg⟩
    have hsum := sum_deg_le_lcm_deg_add_budget_K hinj hcomp
    have hle : (d i).natDegree ≤ ∑ j : Fin L, (d j).natDegree :=
      Finset.single_le_sum (f := fun j => (d j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Sharp compatible-tuple multiplicity bound over `K[X]`:
`#(compatTupleFinsetK h k) ≤ (k + B + 1)^L * q^{k + B}`. -/
theorem card_compatTupleFinsetK_le {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    (k : ℕ) :
    (compatTupleFinsetK h k).card ≤
      (k + pairOverlapBudgetK h + 1) ^ L * qK K ^ (k + pairOverlapBudgetK h) := by
  set M := k + pairOverlapBudgetK h
  set DegVecs := (Fintype.piFinset (fun _ : Fin L => Finset.range (M + 1))).filter
    (fun e : Fin L → ℕ => ∑ i : Fin L, e i ≤ M)
  have hcov : compatTupleFinsetK h k ⊆
      DegVecs.biUnion (fun e => Fintype.piFinset (fun i : Fin L =>
        letI : Fintype (MonicDegK K (e i)) := fintypeMonicDegK K (e i)
        (Finset.univ : Finset (MonicDegK K (e i))).image Subtype.val)) := by
    intro d hd
    obtain ⟨hcomp, hdeg⟩ := (mem_compatTupleFinsetK hinj).mp hd
    have hsum := sum_deg_le_lcm_deg_add_budget_K hinj hcomp
    rw [hdeg] at hsum
    refine Finset.mem_biUnion.mpr ⟨fun i => (d i).natDegree, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), hsum⟩
      have hle : (d i).natDegree ≤ ∑ j : Fin L, (d j).natDegree :=
        Finset.single_le_sum (f := fun j => (d j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · refine Fintype.mem_piFinset.mpr (fun i => ?_)
      let _ : Fintype (MonicDegK K (d i).natDegree) := fintypeMonicDegK K (d i).natDegree
      exact Finset.mem_image.mpr ⟨⟨d i, hcomp.1 i, rfl⟩, Finset.mem_univ _, rfl⟩
  have hq1 : 1 ≤ qK K := le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  calc (compatTupleFinsetK h k).card
      ≤ ∑ e ∈ DegVecs, (Fintype.piFinset (fun i : Fin L =>
          letI : Fintype (MonicDegK K (e i)) := fintypeMonicDegK K (e i)
          (Finset.univ : Finset (MonicDegK K (e i))).image Subtype.val)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ DegVecs, qK K ^ M := Finset.sum_le_sum (fun e he => by
        rw [Fintype.card_piFinset]
        calc ∏ i : Fin L,
              (letI : Fintype (MonicDegK K (e i)) := fintypeMonicDegK K (e i)
               ((Finset.univ : Finset (MonicDegK K (e i))).image Subtype.val).card)
            ≤ ∏ i : Fin L, qK K ^ (e i) := Finset.prod_le_prod (fun i _ => by
              let _ : Fintype (MonicDegK K (e i)) := fintypeMonicDegK K (e i)
              exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_monicDegK]))
          _ = qK K ^ (∑ i : Fin L, e i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ qK K ^ M := Nat.pow_le_pow_right hq1 (Finset.mem_filter.mp he).2)
    _ = DegVecs.card * qK K ^ M := by simp
    _ ≤ (M + 1) ^ L * qK K ^ M := Nat.mul_le_mul_right _ (by
        calc DegVecs.card ≤ (Fintype.piFinset (fun _ : Fin L => Finset.range (M + 1))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = (M + 1) ^ L := by rw [Fintype.card_piFinset]; simp)

omit [CharP K 2] in
theorem prod_lamK_eq_sum_tupleBox_K {L N : ℕ} (h : Fin L → K[X]) {F : K[X]}
    (hmon : ∀ i : Fin L, (F + h i).Monic) (hdeg : ∀ i : Fin L, (F + h i).natDegree / 2 ≤ N) :
    (∏ i : Fin L, lamK (F + h i)) =
      ∑ d ∈ tupleBoxFinsetK K L N,
        if ∀ i : Fin L, (d i) ^ 2 ∣ F + h i
        then ∏ i : Fin L, muK ((F + h i) /ₘ (d i) ^ 2)
        else 0 := by
  have h1 : ∀ i : Fin L, lamK (F + h i) =
      ∑ p ∈ monicDegLeFinsetK K N,
        if p ^ 2 ∣ F + h i then muK ((F + h i) /ₘ p ^ 2) else 0 :=
    fun i => lamK_eq_sum_sqDiv_K (hmon i) (hdeg i)
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  unfold tupleBoxFinsetK
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hall : ∀ i : Fin L, (d i) ^ 2 ∣ F + h i
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])

/-! ## §3. Exact AP-to-Dilated Bijection & Non-Degeneracy -/

/-- Full-space Liouville correlation average over `MonicDegK K n`. -/
noncomputable def liouvilleFullSpaceCorrK (K : Type*) [Field K] [Fintype K]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) : ℝ :=
  letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  (1 / (qK K : ℝ) ^ n) * ((∑ F : MonicDegK K n, ∏ i : Fin L, lamK (F.1 + h i) : ℤ) : ℝ)

/-- Dilated Mobius correlation over `MonicDegK K n'`:
`(1 / q^{n'}) * ∑_{G ∈ M_{n'}} ∏_i muK((c i)^2 * G + a i)`. -/
noncomputable def dilatedCorrK {L : ℕ} (c a : Fin L → K[X]) (n' : ℕ) : ℝ :=
  letI : Fintype (MonicDegK K n') := fintypeMonicDegK K n'
  (1 / (qK K : ℝ) ^ n') *
    ((∑ G : MonicDegK K n', ∏ i : Fin L, muK ((c i) ^ 2 * G.1 + a i) : ℤ) : ℝ)

/-- Maximum polynomial degree among shifts `h`. -/
noncomputable def shiftMaxPolyDegK {L : ℕ} (h : Fin L → K[X]) : ℕ :=
  (Finset.univ : Finset (Fin L)).sup (fun i => (h i).natDegree)

omit [Fintype K] [CharP K 2] in
theorem natDegree_le_shiftMaxPolyDegK {L : ℕ} (h : Fin L → K[X]) (i : Fin L) :
    (h i).natDegree ≤ shiftMaxPolyDegK h :=
  Finset.le_sup (f := fun j => (h j).natDegree) (Finset.mem_univ i)

omit [Fintype K] [CharP K 2] in
theorem abs_prod_lamK_le_one {L : ℕ} (h : Fin L → K[X]) (F : K[X]) :
    |((∏ i : Fin L, lamK (F + h i) : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast (by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => abs_lamK_le_one (F + h i))).trans_eq Finset.prod_const_one
      : |∏ i : Fin L, lamK (F + h i)| ≤ 1)

omit [Fintype K] [CharP K 2] in
theorem abs_prod_muK_le_one_31a {L : ℕ} (f : Fin L → K[X]) :
    |((∏ i : Fin L, muK (f i) : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast (by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
      unfold muK; split_ifs <;> simp [abs_pow])).trans_eq Finset.prod_const_one
      : |∏ i : Fin L, muK (f i)| ≤ 1)

theorem abs_liouvilleFullSpaceCorrK_le_one {L : ℕ} (h : Fin L → K[X]) (n : ℕ) :
    |liouvilleFullSpaceCorrK K h n| ≤ 1 := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  unfold liouvilleFullSpaceCorrK
  rw [abs_mul, abs_of_nonneg (by positivity), Int.cast_sum]
  calc (1 / (qK K : ℝ) ^ n) * |∑ F : MonicDegK K n, ((∏ i : Fin L, lamK (F.1 + h i) : ℤ) : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ n) * ∑ _F : MonicDegK K n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun F _ => abs_prod_lamK_le_one h F.1))) (by positivity)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hqpos.ne']

theorem abs_dilatedCorrK_le_one {L : ℕ} (c a : Fin L → K[X]) (n' : ℕ) :
    |dilatedCorrK c a n'| ≤ 1 := by
  let _ : Fintype (MonicDegK K n') := fintypeMonicDegK K n'
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  unfold dilatedCorrK
  rw [abs_mul, abs_of_nonneg (by positivity), Int.cast_sum]
  calc (1 / (qK K : ℝ) ^ n') * |∑ G : MonicDegK K n', ((∏ i : Fin L, muK ((c i) ^ 2 * G.1 + a i) : ℤ) : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ n') * ∑ _G : MonicDegK K n', (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun G _ => abs_prod_muK_le_one_31a _))) (by positivity)
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hqpos.ne']

omit [CharP K 2] in
/-- Exact count of `F ∈ MonicDegK K n` with `Q ∣ F + a` for monic `Q` of degree `≤ n`. -/
theorem card_monicDegK_dvd_add {n : ℕ} {Q : K[X]} (hQm : Q.Monic) (hQn : Q.natDegree ≤ n) (a : K[X]) :
    letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    ((Finset.univ : Finset (MonicDegK K n)).filter (fun F => Q ∣ F.1 + a)).card =
      qK K ^ (n - Q.natDegree) := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let _ : Fintype (MonicDegK K (n - Q.natDegree)) := fintypeMonicDegK K (n - Q.natDegree)
  rw [← card_monicDegK (K := K) (n - Q.natDegree), ← Finset.card_univ]
  set r := (-a) %ₘ Q
  have hr_dvd : Q ∣ r + a := by
    have hdiv := Polynomial.modByMonic_add_div (-a) Q
    refine ⟨-( (-a) /ₘ Q), ?_⟩
    dsimp only [r]; linear_combination hdiv
  have hr_lt : ∀ G : MonicDegK K (n - Q.natDegree), r.degree < (Q * G.1).degree := fun G => by
    have hQG0 : Q * G.1 ≠ 0 := mul_ne_zero hQm.ne_zero G.2.1.ne_zero
    have hQGdeg : (Q * G.1).natDegree = n := by
      rw [Polynomial.natDegree_mul hQm.ne_zero G.2.1.ne_zero, G.2.2]; omega
    rw [Polynomial.degree_eq_natDegree hQG0, hQGdeg]
    exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt (-a) hQm)
      (by rw [Polynomial.degree_eq_natDegree hQm.ne_zero]; exact_mod_cast hQn)
  symm
  refine Finset.card_bij (fun G _ => ⟨Q * G.1 + r, ?_, ?_⟩) ?_ ?_ ?_
  · exact (hQm.mul G.2.1).add_of_left (hr_lt G)
  · rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (hr_lt G)),
      Polynomial.natDegree_mul hQm.ne_zero G.2.1.ne_zero, G.2.2]; omega
  · intro G _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change Q ∣ Q * G.1 + r + a
    rw [add_assoc]
    exact dvd_add (dvd_mul_right Q G.1) hr_dvd
  · intro G₁ _ G₂ _ heq
    have hv : Q * G₁.1 + r = Q * G₂.1 + r := congrArg Subtype.val heq
    exact Subtype.ext (mul_left_cancel₀ hQm.ne_zero (add_right_cancel hv))
  · intro F hF
    have hQF : Q ∣ F.1 + a := (Finset.mem_filter.mp hF).2
    have hQsub : Q ∣ F.1 - r := by
      have heq : F.1 - r = (F.1 + a) - (r + a) := by ring
      rw [heq]; exact dvd_sub hQF hr_dvd
    set G := (F.1 - r) /ₘ Q
    have hQG : Q * G = F.1 - r := by
      have hdiv := Polynomial.modByMonic_add_div (F.1 - r) Q
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hQm).mpr hQsub, zero_add] at hdiv
    have hr_ltF : r.degree < F.1.degree := by
      rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt (-a) hQm)
        (by rw [Polynomial.degree_eq_natDegree hQm.ne_zero]; exact_mod_cast hQn)
    have hFr_mon : (F.1 - r).Monic := by
      rw [sub_eq_add_neg]; exact F.2.1.add_of_left (by rwa [Polynomial.degree_neg])
    have hFr_deg : (F.1 - r).natDegree = n := by
      rw [sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])), F.2.2]
    have hG0 : G ≠ 0 := fun h0 => hFr_mon.ne_zero (by rw [← hQG, h0, mul_zero])
    have hGm : G.Monic := by
      have hl := congrArg Polynomial.leadingCoeff hQG
      rw [Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul, hFr_mon.leadingCoeff] at hl
      exact hl
    have hGd : G.natDegree = n - Q.natDegree := by
      have hd := congrArg Polynomial.natDegree hQG
      rw [Polynomial.natDegree_mul hQm.ne_zero hG0, hFr_deg] at hd; omega
    refine ⟨⟨G, hGm, hGd⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    change Q * G + r = F.1; rw [hQG, sub_add_cancel]

/-- Exact bijection rewriting a compatible square-divisor AP sum as `dilatedCorrK`. -/
theorem ap_sum_eq_dilatedCorrK {L n : ℕ} (h : Fin L → K[X]) (d : Fin L → K[X])
    (hd : ∀ i, (d i).Monic) {r : K[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i)
    (hDle : 2 * (tupleLcmK d).natDegree ≤ n) :
    letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    let D := tupleLcmK d
    let k := D.natDegree
    let r₀ := r %ₘ D ^ 2
    let c : Fin L → K[X] := fun i => D /ₘ d i
    let a : Fin L → K[X] := fun i => (r₀ + h i) /ₘ (d i) ^ 2
    (1 / (qK K : ℝ) ^ n) *
      ((∑ F : MonicDegK K n,
          if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) else 0 : ℤ) : ℝ) =
      (1 / (qK K : ℝ) ^ (2 * k)) * dilatedCorrK c a (n - 2 * k) := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let _ : Fintype (MonicDegK K (n - 2 * (tupleLcmK d).natDegree)) :=
    fintypeMonicDegK K (n - 2 * (tupleLcmK d).natDegree)
  intro D k r₀ c a
  have hDm : D.Monic := tupleLcmK_monic d
  have hD2m : (D ^ 2).Monic := hDm.pow 2
  have hD2deg : (D ^ 2).natDegree = 2 * k := hDm.natDegree_pow 2
  have hr₀_diff : D ^ 2 ∣ r - r₀ := ⟨r /ₘ D ^ 2, by dsimp only [r₀]; linear_combination (Polynomial.modByMonic_add_div r (D ^ 2)).symm⟩
  have hr₀ : ∀ i, (d i) ^ 2 ∣ r₀ + h i := fun i => by
    have hdiD : (d i) ^ 2 ∣ D ^ 2 := pow_dvd_pow_of_dvd (dvd_tupleLcmK hd i) 2
    have hsum : r₀ + h i = (r + h i) - (r - r₀) := by ring
    rw [hsum]; exact dvd_sub (hr i) (dvd_trans hdiD hr₀_diff)
  have hdc : ∀ i, d i * c i = D := fun i => by
    have hdiv := Polynomial.modByMonic_add_div D (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_tupleLcmK hd i), zero_add] at hdiv
  have hda : ∀ i, (d i) ^ 2 * a i = r₀ + h i := fun i => by
    have hdiv := Polynomial.modByMonic_add_div (r₀ + h i) ((d i) ^ 2)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hr₀ i), zero_add] at hdiv
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hpow : (1 / (qK K : ℝ) ^ n) = (1 / (qK K : ℝ) ^ (2 * k)) * (1 / (qK K : ℝ) ^ (n - 2 * k)) := by
    rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hDle]
  unfold dilatedCorrK
  rw [hpow, mul_assoc]; congr 1; congr 1; congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.univ : Finset (MonicDegK K n)).filter (fun F => ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i) =
      (Finset.univ : Finset (MonicDegK K n)).filter (fun F => D ^ 2 ∣ F.1 - r₀) := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact compatible_class_iff_K hd hr₀ F.1
  rw [hfilt]
  have hk_le : 2 * k ≤ n := hDle
  have hr₀_lt : ∀ G : MonicDegK K (n - 2 * k), r₀.degree < (D ^ 2 * G.1).degree := fun G => by
    have h0 : D ^ 2 * G.1 ≠ 0 := mul_ne_zero hD2m.ne_zero G.2.1.ne_zero
    have hdeg : (D ^ 2 * G.1).natDegree = n := by
      rw [Polynomial.natDegree_mul hD2m.ne_zero G.2.1.ne_zero, hD2deg, G.2.2]; omega
    rw [Polynomial.degree_eq_natDegree h0, hdeg]
    exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt r hD2m)
      (by rw [Polynomial.degree_eq_natDegree hD2m.ne_zero, hD2deg]; exact_mod_cast hk_le)
  symm
  refine Finset.sum_bij (fun G _ => ⟨D ^ 2 * G.1 + r₀, (hD2m.mul G.2.1).add_of_left (hr₀_lt G), by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (hr₀_lt G)),
      Polynomial.natDegree_mul hD2m.ne_zero G.2.1.ne_zero, hD2deg, G.2.2]; omega⟩) ?_ ?_ ?_ ?_
  · intro G _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change D ^ 2 ∣ D ^ 2 * G.1 + r₀ - r₀
    rw [add_sub_cancel_right]; exact dvd_mul_right _ _
  · intro G₁ _ G₂ _ heq
    have hv : D ^ 2 * G₁.1 + r₀ = D ^ 2 * G₂.1 + r₀ := congrArg Subtype.val heq
    exact Subtype.ext (mul_left_cancel₀ hD2m.ne_zero (add_right_cancel hv))
  · intro F hF
    have hDF : D ^ 2 ∣ F.1 - r₀ := (Finset.mem_filter.mp hF).2
    set G := (F.1 - r₀) /ₘ D ^ 2
    have hDG : D ^ 2 * G = F.1 - r₀ := by
      have hdiv := Polynomial.modByMonic_add_div (F.1 - r₀) (D ^ 2)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hD2m).mpr hDF, zero_add] at hdiv
    have hr₀_ltF : r₀.degree < F.1.degree := by
      rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt r hD2m)
        (by rw [Polynomial.degree_eq_natDegree hD2m.ne_zero, hD2deg]; exact_mod_cast hDle)
    have hFr_mon : (F.1 - r₀).Monic := by
      rw [sub_eq_add_neg]; exact F.2.1.add_of_left (by rwa [Polynomial.degree_neg])
    have hFr_deg : (F.1 - r₀).natDegree = n := by
      rw [sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])), F.2.2]
    have hG0 : G ≠ 0 := fun h0 => hFr_mon.ne_zero (by rw [← hDG, h0, mul_zero])
    have hGm : G.Monic := by
      have hl := congrArg Polynomial.leadingCoeff hDG
      rw [Polynomial.leadingCoeff_mul, hD2m.leadingCoeff, one_mul, hFr_mon.leadingCoeff] at hl
      exact hl
    have hGd : G.natDegree = n - 2 * k := by
      have hd' := congrArg Polynomial.natDegree hDG
      rw [Polynomial.natDegree_mul hD2m.ne_zero hG0, hD2deg, hFr_deg] at hd'; omega
    refine ⟨⟨G, hGm, hGd⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    change D ^ 2 * G + r₀ = F.1; rw [hDG, sub_add_cancel]
  · intro G _
    refine Finset.prod_congr rfl (fun i _ => ?_)
    congr 1
    have heq : D ^ 2 * G.1 + r₀ + h i = (d i) ^ 2 * ((c i) ^ 2 * G.1 + a i) := by
      rw [mul_add, ← mul_assoc, ← mul_pow, hdc i, hda i]; ring
    rw [heq, Polynomial.mul_divByMonic_cancel_left _ ((hd i).pow 2)]

omit [Fintype K] in
/-- Properties of the dilated tuple `(c, a)` extracted from a compatible square-divisor tuple `d`. -/
theorem dilated_tuple_props {L : ℕ} {h d : Fin L → K[X]} (hinj : Function.Injective h)
    (hd : ∀ i, (d i).Monic) {r : K[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i) :
    let D := tupleLcmK d
    let k := D.natDegree
    let r₀ := r %ₘ D ^ 2
    let c : Fin L → K[X] := fun i => D /ₘ d i
    let a : Fin L → K[X] := fun i => (r₀ + h i) /ₘ (d i) ^ 2
    (∀ i, (c i).Monic ∧ (c i).natDegree ≤ k) ∧
    (∀ i, (a i).natDegree ≤ max (2 * k) (shiftMaxPolyDegK h)) ∧
    (∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0) := by
  intro D k r₀ c a
  have hDm : D.Monic := tupleLcmK_monic d
  have hD2m : (D ^ 2).Monic := hDm.pow 2
  have hD2deg : (D ^ 2).natDegree = 2 * k := hDm.natDegree_pow 2
  have hr₀_diff : D ^ 2 ∣ r - r₀ := ⟨r /ₘ D ^ 2, by dsimp only [r₀]; linear_combination (Polynomial.modByMonic_add_div r (D ^ 2)).symm⟩
  have hr₀ : ∀ i, (d i) ^ 2 ∣ r₀ + h i := fun i => by
    have hdiD : (d i) ^ 2 ∣ D ^ 2 := pow_dvd_pow_of_dvd (dvd_tupleLcmK hd i) 2
    have hsum : r₀ + h i = (r + h i) - (r - r₀) := by ring
    rw [hsum]; exact dvd_sub (hr i) (dvd_trans hdiD hr₀_diff)
  have hdc : ∀ i, d i * c i = D := fun i => by
    have hdiv := Polynomial.modByMonic_add_div D (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_tupleLcmK hd i), zero_add] at hdiv
  have hda : ∀ i, (d i) ^ 2 * a i = r₀ + h i := fun i => by
    have hdiv := Polynomial.modByMonic_add_div (r₀ + h i) ((d i) ^ 2)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hr₀ i), zero_add] at hdiv
  have hc_props : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k := fun i => by
    have hc0 : c i ≠ 0 := fun h0 => hDm.ne_zero (by rw [← hdc i, h0, mul_zero])
    have hcm : (c i).Monic := by
      have hl := congrArg Polynomial.leadingCoeff (hdc i)
      rw [Polynomial.leadingCoeff_mul, (hd i).leadingCoeff, one_mul, hDm.leadingCoeff] at hl
      exact hl
    have hcd : (c i).natDegree ≤ k := by
      have hd' := congrArg Polynomial.natDegree (hdc i)
      rw [Polynomial.natDegree_mul (hd i).ne_zero hc0] at hd'; omega
    exact ⟨hcm, hcd⟩
  have hr₀_deg : r₀.natDegree ≤ 2 * k := by
    by_cases hD1 : D ^ 2 = 1
    · simp [r₀, hD1]
    · exact le_of_lt (by simpa [hD2deg] using Polynomial.natDegree_modByMonic_lt r hD2m hD1)
  refine ⟨hc_props, fun i => ?_, fun i j hij h0 => ?_⟩
  · by_cases ha0 : a i = 0
    · rw [ha0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have h1 := congrArg Polynomial.natDegree (hda i)
      rw [Polynomial.natDegree_mul ((hd i).pow 2).ne_zero ha0] at h1
      have h2 : (r₀ + h i).natDegree ≤ max (2 * k) (shiftMaxPolyDegK h) :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le_max hr₀_deg (natDegree_le_shiftMaxPolyDegK h i))
      omega
  · have hmul : (d i) ^ 2 * (d j) ^ 2 * ((c j) ^ 2 * a i + (c i) ^ 2 * a j) = D ^ 2 * (h i + h j) := by
      calc (d i) ^ 2 * (d j) ^ 2 * ((c j) ^ 2 * a i + (c i) ^ 2 * a j)
          = (d j * c j) ^ 2 * ((d i) ^ 2 * a i) + (d i * c i) ^ 2 * ((d j) ^ 2 * a j) := by ring
        _ = D ^ 2 * (r₀ + h i) + D ^ 2 * (r₀ + h j) := by rw [hdc j, hdc i, hda i, hda j]
        _ = D ^ 2 * ((r₀ + r₀) + (h i + h j)) := by ring
        _ = D ^ 2 * (h i + h j) := by rw [add_self_polyK, zero_add]
    rw [h0, mul_zero] at hmul
    have hhi : h i + h j = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hD2m.ne_zero
    exact hij (hinj (add_eq_zero_iff_eq_polyK.mp hhi))

/-! ## §4. Elementary Series & Three-Region Cutoff Reduction Theorem -/

private theorem succ_pow_sub_le_31a (m k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ (m + 1) - (k : ℝ) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ m := by
  have h1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  have hgeom : ((k + 1 : ℕ) : ℝ) ^ (m + 1) - (k : ℝ) ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (m - j) := by
    have := geom_sum₂_mul ((k + 1 : ℕ) : ℝ) (k : ℝ) (m + 1)
    rw [h1, mul_one] at this
    exact this.symm.trans (Finset.sum_congr rfl (fun _ _ => by simp))
  rw [hgeom]
  calc ∑ j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (m - j)
      ≤ ∑ j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ j * ((k + 1 : ℕ) : ℝ) ^ (m - j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) _) (by positivity))
    _ = ∑ _j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ m :=
        Finset.sum_congr rfl (fun j hj => by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))])
    _ = ((m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ m := by simp

theorem sum_pow_mul_half_pow_le_31a (m : ℕ) :
    ∃ A > 0, ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ k ≤ A := by
  induction m with
  | zero =>
    refine ⟨2, by norm_num, fun N => ?_⟩
    simp only [pow_zero, one_mul]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    linarith
  | succ m ih =>
    obtain ⟨A, hApos, hA⟩ := ih
    refine ⟨2 + 2 * ((m + 1 : ℕ) : ℝ) * A, by positivity, fun N => ?_⟩
    cases N with
    | zero => simp; positivity
    | succ N =>
      set S := ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k
      have hshift : (1 / 2 : ℝ) * S =
          ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1) +
            ((N + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
        dsimp only [S]; rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun k _ => by rw [pow_succ]; ring)
        · rw [pow_succ]; ring
      have hhead : S = 1 + ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
        dsimp only [S]; rw [Finset.sum_range_succ', add_comm]; simp [Nat.add_assoc]
      have hdiff : (1 / 2 : ℝ) * S ≤
          1 + ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
        have hsub : S - (1 / 2 : ℝ) * S =
            1 + (∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1)) -
              ((N + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
          rw [hshift, hhead]
          have hmerge : (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1)) -
              (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1)) =
              ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
          linarith
        have htail_nn : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (N + 1) := by positivity
        linarith
      have hstep_le : ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1) ≤
          ((m + 1 : ℕ) : ℝ) * A := by
        calc _ ≤ ∑ k ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ m) * (1 / 2 : ℝ) ^ (k + 1) :=
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (succ_pow_sub_le_31a m (k + 1)) (by positivity))
          _ = ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
          _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.sum_range_succ']
              have h1_nn : (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ 0 := by positivity
              linarith
          _ ≤ ((m + 1 : ℕ) : ℝ) * A := mul_le_mul_of_nonneg_left (hA (N + 1)) (by positivity)
      linarith

theorem sq_succ_le_four_mul_two_pow (j : ℕ) : (j + 1) ^ 2 ≤ 4 * 2 ^ j := by
  induction j with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ p =>
        have h1 : (p + 4) ^ 2 ≤ 2 * (p + 3) ^ 2 := by
          have hdiff : 2 * (p + 3) ^ 2 = (p + 4) ^ 2 + (p ^ 2 + 4 * p + 2) := by ring
          omega
        calc (p + 3 + 1) ^ 2 = (p + 4) ^ 2 := by ring
          _ ≤ 2 * (p + 3) ^ 2 := h1
          _ ≤ 2 * (4 * 2 ^ (p + 2)) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (p + 3) := by rw [pow_succ]; ring

/-- Cutoff degree `K_cut(n) = 4 * (Nat.log 2 n + 1)` separating Region A from Region B. -/
def kCut (n : ℕ) : ℕ := 4 * (Nat.log 2 n + 1)

theorem half_pow_Icc_tail_le_sq {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) :
    (L : ℝ) * ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), (1 / (qK K : ℝ)) ^ j ≤
      (16 * (L : ℝ) ^ 3) / (n : ℝ) ^ 2 := by
  set J0 := n / (2 * L)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hinv_le : (1 / (qK K : ℝ)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hqge2
  have hgeom_tail : ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / (qK K : ℝ)) ^ j ≤ (1 / 2 : ℝ) ^ J0 := by
    have h1 : ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / (qK K : ℝ)) ^ j ≤
        ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (by positivity) hinv_le j)
    refine h1.trans ?_
    by_cases hlt : n / 2 < J0 + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · push Not at hlt
      have hre : ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / 2 : ℝ) ^ j =
          (1 / 2 : ℝ) ^ (J0 + 1) * ∑ t ∈ Finset.range (n / 2 - J0), (1 / 2 : ℝ) ^ t := by
        rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun t _ => J0 + 1 + t)
          (fun t ht => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega))
          (fun _ _ _ _ heq => by omega)
          (fun j hj => ⟨j - (J0 + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
            by have := Finset.mem_Icc.mp hj; omega⟩)
          (fun t _ => by rw [← pow_add])
      rw [hre, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 2 - J0) := by positivity
      have heq2 : ((1 / 2 : ℝ) ^ (n / 2 - J0) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n / 2 - J0) := by ring
      have h2 : ((1 / 2 : ℝ) ^ (n / 2 - J0) - 1) / (1 / 2 - 1) ≤ 2 := by linarith
      calc _ ≤ (1 / 2 : ℝ) ^ (J0 + 1) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / 2 : ℝ) ^ J0 := by rw [pow_succ]; ring
  have hpow_inv : (1 / 2 : ℝ) ^ J0 ≤ (16 * (L : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    have hn_le : n ≤ 2 * L * (J0 + 1) := by
      have := Nat.div_add_mod n (2 * L)
      have := Nat.mod_lt n (by omega : 0 < 2 * L)
      dsimp only [J0]; nlinarith
    have hsq_nat : n ^ 2 ≤ 16 * L ^ 2 * 2 ^ J0 := by
      calc n ^ 2 ≤ (2 * L * (J0 + 1)) ^ 2 := Nat.pow_le_pow_left hn_le 2
        _ = 4 * L ^ 2 * (J0 + 1) ^ 2 := by ring
        _ ≤ 4 * L ^ 2 * (4 * 2 ^ J0) := Nat.mul_le_mul_left _ (sq_succ_le_four_mul_two_pow J0)
        _ = 16 * L ^ 2 * 2 ^ J0 := by ring
    have hsqR : (n : ℝ) ^ 2 ≤ 16 * (L : ℝ) ^ 2 * (2 : ℝ) ^ J0 := by exact_mod_cast hsq_nat
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by exact_mod_cast (by positivity : 0 < n ^ 2))]
    linarith
  calc (L : ℝ) * ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / (qK K : ℝ)) ^ j
      ≤ (L : ℝ) * (1 / 2 : ℝ) ^ J0 := mul_le_mul_of_nonneg_left hgeom_tail (Nat.cast_nonneg L)
    _ ≤ (L : ℝ) * ((16 * (L : ℝ) ^ 2) / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_inv (Nat.cast_nonneg L)
    _ = (16 * (L : ℝ) ^ 3) / (n : ℝ) ^ 2 := by ring

private theorem regionC_tail_bound_K {L n : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (hn : shiftMaxPolyDegK h + 2 ≤ n) :
    letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    let BigD := (tupleBoxFinsetK K L (n / 2)).filter (fun d => n / 2 < (tupleLcmK d).natDegree)
    (1 / (qK K : ℝ) ^ n) *
      |∑ F : MonicDegK K n,
          ∑ d ∈ BigD,
            if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)
            else 0| ≤
      (16 * (L : ℝ) ^ 3) / (n : ℝ) ^ 2 := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  intro BigD
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hFhi_mon : ∀ (F : MonicDegK K n) (i : Fin L), (F.1 + h i).Monic ∧ (F.1 + h i).natDegree = n := fun F i => by
    have hhi_le : (h i).natDegree < n := lt_of_le_of_lt (natDegree_le_shiftMaxPolyDegK h i) (by omega)
    have hlt : (h i).degree < F.1.degree := by
      rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hhi_le)
    exact ⟨F.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F.2.2]; exact hhi_le), F.2.2]⟩
  have hpt : ∀ F : MonicDegK K n,
      |∑ d ∈ BigD,
          if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)
          else 0| ≤
      ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2),
        (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
         ∑ p : MonicDegK K j, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) := fun F => by
    let dF : Fin L → K[X] := fun i => sqPartK (F.1 + h i)
    have hzero : ∀ d ∈ BigD, d ≠ dF →
        (if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
         then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)
         else 0) = 0 := fun d hd hne => by
      by_cases hall : ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
      · rw [ite_eq_left hall]
        have hdm : ∀ i, (d i).Monic := fun i => (mem_tupleBoxFinsetK.mp (Finset.mem_filter.mp hd).1 i).1
        have hex : ∃ i : Fin L, d i ≠ dF i := by
          by_contra hall_eq; push Not at hall_eq; exact hne (funext hall_eq)
        obtain ⟨i₀, hi₀⟩ := hex
        have hnsq : ¬ Squarefree ((F.1 + h i₀) /ₘ (d i₀) ^ 2) := fun hsq => by
          have hdiv := Polynomial.modByMonic_add_div (F.1 + h i₀) ((d i₀) ^ 2)
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd ((hdm i₀).pow 2)).mpr (hall i₀), zero_add] at hdiv
          have hqm : ((F.1 + h i₀) /ₘ (d i₀) ^ 2).Monic := by
            have hl := congrArg Polynomial.leadingCoeff hdiv
            rw [Polynomial.leadingCoeff_mul, ((hdm i₀).pow 2).leadingCoeff, one_mul,
              (hFhi_mon F i₀).1.leadingCoeff] at hl
            exact hl
          obtain ⟨hSm, hGm, hGsqf, hfac⟩ := sqPartK_props (hFhi_mon F i₀).1
          exact hi₀ (sq_mul_sqf_unique_K (hdm i₀) hqm hsq hdiv.symm hSm hGm hGsqf hfac).1
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (muK_of_not_squarefree hnsq)]; simp
      · simp only [hall, ↓reduceIte]
    by_cases hmem : dF ∈ BigD
    · rw [Finset.sum_eq_single dF (fun d hd hne => hzero d hd hne) (fun hnot => absurd hmem hnot)]
      have hle1 : |(if ∀ i : Fin L, (dF i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (dF i) ^ 2) : ℤ) : ℝ) else 0)| ≤ 1 := by
        split_ifs
        · exact abs_prod_muK_le_one_31a _
        · simp
      have hdF_mon : ∀ i, (dF i).Monic := fun i => (sqPartK_props (hFhi_mon F i).1).1
      have hdeg_gt : n / 2 < (tupleLcmK dF).natDegree := (Finset.mem_filter.mp hmem).2
      have hsum_gt : n / 2 < ∑ i : Fin L, (dF i).natDegree :=
        lt_of_lt_of_le hdeg_gt (natDegree_tupleLcmK_le_sum hdF_mon)
      have hex_i : ∃ i : Fin L, n / (2 * L) < (dF i).natDegree := by
        by_contra hall_le; push Not at hall_le
        have hle_sum : (∑ i : Fin L, (dF i).natDegree) ≤ L * (n / (2 * L)) := by
          calc _ ≤ ∑ _i : Fin L, (n / (2 * L)) := Finset.sum_le_sum (fun i _ => hall_le i)
            _ = L * (n / (2 * L)) := by simp
        have hmul_le : 2 * (L * (n / (2 * L))) ≤ n := by rw [← mul_assoc]; exact Nat.mul_div_le n (2 * L)
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hi₀_le : (dF i₀).natDegree ≤ n / 2 := (mem_tupleBoxFinsetK.mp (Finset.mem_filter.mp hmem).1 i₀).2
      have hdF_dvd : (dF i₀) ^ 2 ∣ F.1 + h i₀ := ⟨sqfCoreK (F.1 + h i₀), (sqPartK_props (hFhi_mon F i₀).1).2.2.2⟩
      let _ : Fintype (MonicDegK K (dF i₀).natDegree) := fintypeMonicDegK K (dF i₀).natDegree
      have h1_le : (1 : ℝ) ≤ ∑ p : MonicDegK K (dF i₀).natDegree, if p.1 ^ 2 ∣ F.1 + h i₀ then (1 : ℝ) else 0 := by
        have h := Finset.single_le_sum
          (f := fun p : MonicDegK K (dF i₀).natDegree => if p.1 ^ 2 ∣ F.1 + h i₀ then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨dF i₀, hdF_mon i₀, rfl⟩ : MonicDegK K (dF i₀).natDegree))
        rwa [ite_eq_left hdF_dvd] at h
      have h2_le := h1_le.trans (Finset.single_le_sum
        (s := Finset.Icc (n / (2 * L) + 1) (n / 2))
        (f := fun j =>
          letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
          ∑ p : MonicDegK K j, if p.1 ^ 2 ∣ F.1 + h i₀ then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        (Finset.mem_Icc.mpr ⟨by omega, hi₀_le⟩))
      exact (hle1.trans h2_le).trans (Finset.single_le_sum
        (f := fun i => ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2),
          letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
          ∑ p : MonicDegK K j, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
        (Finset.mem_univ i₀))
    · rw [Finset.sum_eq_zero (fun d hd => hzero d hd (fun heq => hmem (heq ▸ hd))), abs_zero]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  have hsum_le : (1 / (qK K : ℝ) ^ n) *
        |∑ F : MonicDegK K n, ∑ d ∈ BigD,
            if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0| ≤
      (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2),
        (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
         ∑ p : MonicDegK K j, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) :=
    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F _ => hpt F)))
      (by positivity)
  refine hsum_le.trans ?_
  have hswap : (∑ F : MonicDegK K n, ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2),
        (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
         ∑ p : MonicDegK K j, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0)) =
      ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2),
        (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
         ∑ p : MonicDegK K j, ∑ F : MonicDegK K n, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  rw [hswap]
  have heval : (1 / (qK K : ℝ) ^ n) *
        ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2),
          (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
           ∑ p : MonicDegK K j, ∑ F : MonicDegK K n, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) =
      (L : ℝ) * ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), (1 / (qK K : ℝ)) ^ j := by
    rw [Finset.mul_sum]
    have hper_i : ∀ i : Fin L, (1 / (qK K : ℝ) ^ n) *
        ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2),
          (letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
           ∑ p : MonicDegK K j, ∑ F : MonicDegK K n, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), (1 / (qK K : ℝ)) ^ j := fun i => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j hj => ?_)
      let _ : Fintype (MonicDegK K j) := fintypeMonicDegK K j
      have hj_le := (Finset.mem_Icc.mp hj).2
      have hinner : ∀ p : MonicDegK K j,
          (∑ F : MonicDegK K n, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) = (qK K : ℝ) ^ (n - 2 * j) := fun p => by
        have hp2m : (p.1 ^ 2).Monic := p.2.1.pow 2
        have hp2d : (p.1 ^ 2).natDegree = 2 * j := by rw [p.2.1.natDegree_pow, p.2.2]
        have hcnt := card_monicDegK_dvd_add (K := K) (n := n) hp2m (by omega) (h i)
        rw [hp2d] at hcnt
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcnt]
        push_cast; rfl
      rw [Finset.sum_congr rfl (fun p _ => hinner p), Finset.sum_const, Finset.card_univ,
        card_monicDegK, nsmul_eq_mul]
      push_cast
      rw [one_div_pow, show (qK K : ℝ) ^ n = (qK K : ℝ) ^ j * ((qK K : ℝ) ^ j * (qK K : ℝ) ^ (n - 2 * j)) by
        rw [← pow_add, ← pow_add]; congr 1; omega]
      field_simp [hqpos.ne']
    simp_rw [hper_i]; simp
  rw [heval]
  exact half_pow_Icc_tail_le_sq hL (by omega)

/-- Region B tail bound (`k ≥ kCut n`): trivial bound `|dilatedCorrK| ≤ 1` yields `O_{L,B}(1 / n^2)`. -/
theorem regionB_tail_bound_K (L B : ℕ) :
    ∃ C_B > 0, ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
        (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k ≤ C_B / (n : ℝ) ^ 2 := by
  obtain ⟨A, hApos, hA⟩ := sum_pow_mul_half_pow_le_31a L
  refine ⟨((4 + B + 1 : ℕ) : ℝ) ^ L * A ^ 2, by positivity, fun n hn => ?_⟩
  set b := Nat.log 2 n + 1
  have hb_gt : n < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hinv_le : (1 / (qK K : ℝ)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hqge2
  have hterm_b : ((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (2 * b) ≤
      ((4 + B + 1 : ℕ) : ℝ) ^ L * A := by
    have hlin : 4 * b + B + 1 ≤ (4 + B + 1) * (b + 1) := by nlinarith
    have hlinR : ((4 * b + B + 1 : ℕ) : ℝ) ≤ ((4 + B + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlin
    have hpowL : ((4 * b + B + 1 : ℕ) : ℝ) ^ L ≤ ((4 + B + 1 : ℕ) : ℝ) ^ L * ((b + 1 : ℕ) : ℝ) ^ L := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlinR L
    have hhalf : (1 / 2 : ℝ) ^ (2 * b) ≤ (1 / 2 : ℝ) ^ b :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hsingle : ((b + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ b ≤ A := by
      have hs := Finset.single_le_sum
        (s := Finset.range (b + 1))
        (f := fun k => ((k + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ k)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self b))
      exact hs.trans (hA (b + 1))
    calc ((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (2 * b)
        ≤ (((4 + B + 1 : ℕ) : ℝ) ^ L * ((b + 1 : ℕ) : ℝ) ^ L) * (1 / 2 : ℝ) ^ b :=
          mul_le_mul hpowL hhalf (by positivity) (by positivity)
      _ = ((4 + B + 1 : ℕ) : ℝ) ^ L * (((b + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ b) := by ring
      _ ≤ ((4 + B + 1 : ℕ) : ℝ) ^ L * A := mul_le_mul_of_nonneg_left hsingle (by positivity)
  have hinv_n2 : (1 / 2 : ℝ) ^ (2 * b) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [one_div_pow]
    have h2 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * b) := by
      have : n ^ 2 ≤ 2 ^ (2 * b) := by
        rw [show 2 * b = b * 2 by ring, pow_mul]
        exact Nat.pow_le_pow_left (le_of_lt hb_gt) 2
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by exact_mod_cast (by positivity : 0 < n ^ 2)) h2
  have hsub_le : ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
        (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k ≤
      (((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (4 * b)) *
        ∑ t ∈ Finset.range (n / 2 + 1), ((t + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ t := by
    rw [Finset.mul_sum]
    have hbij : ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
          (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k ≤
        ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
          (((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (4 * b)) *
            (((k - 4 * b + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (k - 4 * b)) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hge : 4 * b ≤ k := (Finset.mem_filter.mp hk).2
      have hkl : k + B + 1 ≤ (4 * b + B + 1) * (k - 4 * b + 1) := by
        set t := k - 4 * b
        have hkt : k = 4 * b + t := (Nat.add_sub_of_le hge).symm
        rw [hkt]; nlinarith
      have hpow1 : (((k + B + 1) ^ L : ℕ) : ℝ) ≤
          ((4 * b + B + 1 : ℕ) : ℝ) ^ L * ((k - 4 * b + 1 : ℕ) : ℝ) ^ L := by
        push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkl) L
      have hpow2 : (1 / (qK K : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ (4 * b) * (1 / 2 : ℝ) ^ (k - 4 * b) := by
        rw [← pow_add, Nat.add_sub_of_le hge]
        exact pow_le_pow_left₀ (by positivity) hinv_le k
      calc (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k
          ≤ (((4 * b + B + 1 : ℕ) : ℝ) ^ L * ((k - 4 * b + 1 : ℕ) : ℝ) ^ L) *
              ((1 / 2 : ℝ) ^ (4 * b) * (1 / 2 : ℝ) ^ (k - 4 * b)) :=
            mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
        _ = _ := by ring
    refine hbij.trans ?_
    set S := (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k)
    have hrew : ∑ k ∈ S, (((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (4 * b)) *
          (((k - 4 * b + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (k - 4 * b)) =
        ∑ t ∈ S.image (fun k => k - 4 * b),
          (((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (4 * b)) *
            (((t + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ t) := by
      symm
      refine Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq => by
        have h1 : 4 * b ≤ k₁ := (Finset.mem_filter.mp hk₁).2
        have h2 : 4 * b ≤ k₂ := (Finset.mem_filter.mp hk₂).2
        omega)
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => by positivity)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    have hklt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  have h4b : (1 / 2 : ℝ) ^ (4 * b) = (1 / 2 : ℝ) ^ (2 * b) * (1 / 2 : ℝ) ^ (2 * b) := by
    rw [← pow_add]; congr 1; omega
  calc _ ≤ (((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (4 * b)) * A :=
        hsub_le.trans (mul_le_mul_of_nonneg_left (hA (n / 2 + 1)) (by positivity))
    _ = (((4 * b + B + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ (2 * b)) * (1 / 2 : ℝ) ^ (2 * b) * A := by
        rw [h4b]; ring
    _ ≤ (((4 + B + 1 : ℕ) : ℝ) ^ L * A) * (1 / (n : ℝ) ^ 2) * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul hterm_b hinv_n2 (by positivity) (by positivity)) hApos.le
    _ = ((4 + B + 1 : ℕ) : ℝ) ^ L * A ^ 2 / (n : ℝ) ^ 2 := by ring

/-- **Three-Region Cutoff Reduction Theorem**:
Any uniform Region A (`0 ≤ k < kCut n`) bound `|dilatedCorrK c a (n - 2k)| ≤ C_A * (k + 1)^{A_pow} * (log n)^2 / n^2`
immediately implies the global exponent-2 Liouville Chowla theorem over `K[X]`. -/
theorem thm_liouville_corr_of_regionA_bound_Fq {L : ℕ} (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hinj : Function.Injective h)
    {A_pow N_A : ℕ} {C_A : ℝ} (hCA_pos : 0 < C_A)
    (hRegA : ∀ (n : ℕ), N_A ≤ n → ∀ (d : Fin L → K[X]) (hcomp : isCompatibleTupleK h d),
      (tupleLcmK d).natDegree < kCut n → 2 * (tupleLcmK d).natDegree ≤ n →
      let D := tupleLcmK d
      let k := D.natDegree
      let r₀ := Classical.choose hcomp.2 %ₘ D ^ 2
      |dilatedCorrK (fun i => D /ₘ d i) (fun i => (r₀ + h i) /ₘ (d i) ^ 2) (n - 2 * k)| ≤
        C_A * ((k + 1 : ℕ) : ℝ) ^ A_pow * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |liouvilleFullSpaceCorrK K h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  set B := pairOverlapBudgetK h
  obtain ⟨A_ser, hAser_pos, hAser⟩ := sum_pow_mul_half_pow_le_31a (L + A_pow)
  obtain ⟨C_B, hCB_pos, hCB⟩ := regionB_tail_bound_K (K := K) L B
  set N₀ := max (max N_A (shiftMaxPolyDegK h + 4)) 4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hinv_le : (1 / (qK K : ℝ)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hqge2
  set C_A_tot : ℝ := C_A * (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * A_ser
  set C_BC : ℝ := ((qK K : ℝ) ^ B * C_B + 16 * (L : ℝ) ^ 3) / (Real.log 2) ^ 2
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := C_A_tot + C_BC + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_A_tot, C_BC, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog2_sq_le : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
  by_cases hsm : n < N₀
  · refine (abs_liouvilleFullSpaceCorrK_le_one h n).trans ?_
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hsm
    have h1 : 1 ≤ C_fin * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      dsimp only [C_fin]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul (pow_le_pow_left₀ hn_pos.le hn_le 2) hlog2_sq_le (sq_nonneg _) (sq_nonneg _)
    have hCf_le : C_fin ≤ C := by
      dsimp only [C, C_A_tot, C_BC]; linarith [show (0 : ℝ) ≤ C_A_tot + C_BC by dsimp only [C_A_tot, C_BC]; positivity]
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCf_le (sq_nonneg _)) (sq_nonneg _))
  · push Not at hsm
    let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    have hFhi_mon : ∀ (F : MonicDegK K n) (i : Fin L), (F.1 + h i).Monic ∧ (F.1 + h i).natDegree = n := fun F i => by
      have hhi_le : (h i).natDegree < n := lt_of_le_of_lt (natDegree_le_shiftMaxPolyDegK h i) (by omega)
      have hlt : (h i).degree < F.1.degree := by
        rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hhi_le)
      exact ⟨F.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F.2.2]; exact hhi_le), F.2.2]⟩
    set SmallD := (tupleBoxFinsetK K L (n / 2)).filter (fun d => (tupleLcmK d).natDegree ≤ n / 2)
    set BigD := (tupleBoxFinsetK K L (n / 2)).filter (fun d => n / 2 < (tupleLcmK d).natDegree)
    have hsplit_F : ∀ F : MonicDegK K n, ((∏ i : Fin L, lamK (F.1 + h i) : ℤ) : ℝ) =
        (∑ d ∈ SmallD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0) +
        (∑ d ∈ BigD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0) := fun F => by
      have hexp := prod_lamK_eq_sum_tupleBox_K (N := n / 2) h (fun i => (hFhi_mon F i).1)
        (fun i => by rw [(hFhi_mon F i).2])
      rw [hexp, Int.cast_sum]
      have hcast : ∀ d : Fin L → K[X], ((if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) else 0 : ℤ) : ℝ) =
          if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0 := fun d => by
        split_ifs <;> simp
      simp_rw [hcast]
      have hbig_eq : BigD = (tupleBoxFinsetK K L (n / 2)).filter (fun d => ¬ (tupleLcmK d).natDegree ≤ n / 2) := by
        ext d; simp only [BigD, Finset.mem_filter, not_le]
      rw [hbig_eq, Finset.sum_filter_add_sum_filter_not]
    have htri : |liouvilleFullSpaceCorrK K h n| ≤
        (∑ d ∈ SmallD, (1 / (qK K : ℝ) ^ n) *
          |∑ F : MonicDegK K n, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0|) +
        (1 / (qK K : ℝ) ^ n) *
          |∑ F : MonicDegK K n, ∑ d ∈ BigD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0| := by
      unfold liouvilleFullSpaceCorrK
      rw [abs_mul, abs_of_nonneg (by positivity), Int.cast_sum]
      simp_rw [hsplit_F, Finset.sum_add_distrib]
      have h1 := abs_add_le
        (∑ F : MonicDegK K n, ∑ d ∈ SmallD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)
        (∑ F : MonicDegK K n, ∑ d ∈ BigD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)
      have h2 : |∑ F : MonicDegK K n, ∑ d ∈ SmallD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0| ≤
          ∑ d ∈ SmallD, |∑ F : MonicDegK K n, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0| := by
        rw [Finset.sum_comm]; exact Finset.abs_sum_le_sum_abs _ _
      calc (1 / (qK K : ℝ) ^ n) * |_ + _|
          ≤ (1 / (qK K : ℝ) ^ n) * ((∑ d ∈ SmallD, _) + _) :=
            mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) (by positivity)
        _ = _ := by rw [mul_add, Finset.mul_sum]
    have hSmall_le : (∑ d ∈ SmallD, (1 / (qK K : ℝ) ^ n) *
          |∑ F : MonicDegK K n, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0|) ≤
        C_A_tot * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 + (qK K : ℝ) ^ B * C_B / (n : ℝ) ^ 2 := by
      let boundOfK : ℕ → ℝ := fun k =>
        if k < kCut n then C_A * ((k + 1 : ℕ) : ℝ) ^ A_pow * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2
        else 1
      have hrew_d : ∀ d ∈ SmallD, (1 / (qK K : ℝ) ^ n) *
          |∑ F : MonicDegK K n, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0| ≤
          if isCompatibleTupleK h d then
            (1 / (qK K : ℝ) ^ (2 * (tupleLcmK d).natDegree)) * boundOfK (tupleLcmK d).natDegree
          else 0 := fun d hd => by
        have hm := Finset.mem_filter.mp hd
        have hdm : ∀ i, (d i).Monic := fun i => (mem_tupleBoxFinsetK.mp hm.1 i).1
        by_cases hcomp : isCompatibleTupleK h d
        · rw [ite_eq_left hcomp]
          have hcast_sum : (∑ F : MonicDegK K n, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                then ((∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0) =
              ((∑ F : MonicDegK K n, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                then ∏ i : Fin L, muK ((F.1 + h i) /ₘ (d i) ^ 2) else 0 : ℤ) : ℝ) := by
            rw [Int.cast_sum]; exact Finset.sum_congr rfl (fun F _ => by split_ifs <;> simp)
          rw [hcast_sum, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ n), ← abs_mul]
          rw [ap_sum_eq_dilatedCorrK h d hdm (Classical.choose_spec hcomp.2) (by omega),
            abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [boundOfK]; split_ifs with hlt
          · exact hRegA n (by omega) d hcomp hlt (by omega)
          · exact abs_dilatedCorrK_le_one _ _ _
        · rw [ite_eq_right hcomp]
          have hnone : ∀ F : MonicDegK K n, ¬ (∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i) := fun F hall =>
            hcomp ⟨hdm, F.1, hall⟩
          rw [Finset.sum_eq_zero (fun F _ => ite_eq_right (hnone F)), abs_zero, mul_zero]
      have hsum_k : (∑ d ∈ SmallD, if isCompatibleTupleK h d then
            (1 / (qK K : ℝ) ^ (2 * (tupleLcmK d).natDegree)) * boundOfK (tupleLcmK d).natDegree else 0) ≤
          ∑ k ∈ Finset.range (n / 2 + 1),
            (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k * boundOfK k := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hsub : SmallD.filter (fun d => isCompatibleTupleK h d) ⊆
            (Finset.range (n / 2 + 1)).biUnion (fun k => compatTupleFinsetK h k) := fun d hd => by
          have hm := Finset.mem_filter.mp hd
          exact Finset.mem_biUnion.mpr ⟨(tupleLcmK d).natDegree,
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm.1).2),
            (mem_compatTupleFinsetK hinj).mpr ⟨hm.2, rfl⟩⟩
        have hbnn : ∀ k, 0 ≤ boundOfK k := fun k => by dsimp only [boundOfK]; split_ifs <;> positivity
        calc _ ≤ ∑ d ∈ (Finset.range (n / 2 + 1)).biUnion (fun k => compatTupleFinsetK h k),
                (1 / (qK K : ℝ) ^ (2 * (tupleLcmK d).natDegree)) * boundOfK (tupleLcmK d).natDegree :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (by positivity) (hbnn _))
          _ = ∑ k ∈ Finset.range (n / 2 + 1), ((compatTupleFinsetK h k).card : ℝ) *
                ((1 / (qK K : ℝ) ^ (2 * k)) * boundOfK k) := by
              rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr (fun d h1 h2 =>
                hne (((mem_compatTupleFinsetK hinj).mp h1).2.symm.trans ((mem_compatTupleFinsetK hinj).mp h2).2)))]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [Finset.sum_congr rfl (fun d hd => by rw [((mem_compatTupleFinsetK hinj).mp hd).2]),
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range (n / 2 + 1),
                ((((k + B + 1) ^ L * qK K ^ (k + B) : ℕ) : ℝ) *
                  ((1 / (qK K : ℝ) ^ (2 * k)) * boundOfK k)) :=
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_compatTupleFinsetK_le hinj k) (mul_nonneg (by positivity) (hbnn k)))
          _ = _ := Finset.sum_congr rfl (fun k _ => by
              have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
              push_cast
              rw [one_div_pow, pow_add,
                show (qK K : ℝ) ^ (2 * k) = (qK K : ℝ) ^ k * (qK K : ℝ) ^ k by rw [← pow_add]; congr 1; omega]
              field_simp [hqpos.ne'])
      have hsplit_AB : (∑ k ∈ Finset.range (n / 2 + 1),
            (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k * boundOfK k) =
          (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => k < kCut n),
            (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k *
              (C_A * ((k + 1 : ℕ) : ℝ) ^ A_pow * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) +
          (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
            (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n / 2 + 1)) (fun k => k < kCut n)]
        congr 1
        · exact Finset.sum_congr rfl (fun k hk => by dsimp only [boundOfK]; rw [ite_eq_left (Finset.mem_filter.mp hk).2])
        · have hfeq : (Finset.range (n / 2 + 1)).filter (fun k => ¬ k < kCut n) =
              (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k) := by
            ext k; simp only [Finset.mem_filter, not_lt]
          rw [hfeq]
          exact Finset.sum_congr rfl (fun k hk => by
            dsimp only [boundOfK]; rw [ite_eq_right (not_lt.mpr (Finset.mem_filter.mp hk).2), mul_one])
      have hA_part : (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => k < kCut n),
            (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k *
              (C_A * ((k + 1 : ℕ) : ℝ) ^ A_pow * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
          C_A_tot * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
        have hA_step1 : (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => k < kCut n),
              (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k *
                (C_A * ((k + 1 : ℕ) : ℝ) ^ A_pow * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) ≤
            ∑ k ∈ Finset.range (n / 2 + 1),
              (C_A * (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) *
                (((k + 1 : ℕ) : ℝ) ^ (L + A_pow) * (1 / 2 : ℝ) ^ k) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)).trans (Finset.sum_le_sum (fun k _ => ?_))
          have hkB : k + B + 1 ≤ (B + 1) * (k + 1) := by nlinarith
          have hpowL : (((k + B + 1) ^ L : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ L * ((k + 1 : ℕ) : ℝ) ^ L := by
            push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkB) L
          have hq2 : (1 / (qK K : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) hinv_le k
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hpowL hq2 (by positivity) (by positivity))
            (by positivity : (0 : ℝ) ≤ (qK K : ℝ) ^ B)
          have h2 := mul_le_mul_of_nonneg_right h1
            (by positivity : (0 : ℝ) ≤ C_A * ((k + 1 : ℕ) : ℝ) ^ A_pow * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)
          exact (le_of_eq (by ring)).trans (h2.trans_eq (by rw [pow_add]; ring))
        calc _ ≤ ∑ k ∈ Finset.range (n / 2 + 1),
                (C_A * (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) *
                  (((k + 1 : ℕ) : ℝ) ^ (L + A_pow) * (1 / 2 : ℝ) ^ k) := hA_step1
          _ = (C_A * (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) *
                ∑ k ∈ Finset.range (n / 2 + 1), ((k + 1 : ℕ) : ℝ) ^ (L + A_pow) * (1 / 2 : ℝ) ^ k := by
              rw [← Finset.mul_sum]
          _ ≤ (C_A * (qK K : ℝ) ^ B * ((B + 1 : ℕ) : ℝ) ^ L * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * A_ser :=
              mul_le_mul_of_nonneg_left (hAser (n / 2 + 1)) (by positivity)
          _ = C_A_tot * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by dsimp only [C_A_tot]; ring
      have hB_part : (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
            (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k) ≤
          (qK K : ℝ) ^ B * C_B / (n : ℝ) ^ 2 := by
        have hfac : (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
              (qK K : ℝ) ^ B * (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k) =
            (qK K : ℝ) ^ B * ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => kCut n ≤ k),
              (((k + B + 1) ^ L : ℕ) : ℝ) * (1 / (qK K : ℝ)) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hfac, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hCB n hn) (by positivity)
      exact ((Finset.sum_le_sum hrew_d).trans hsum_k).trans (by rw [hsplit_AB]; exact add_le_add hA_part hB_part)
    have hBig_le := regionC_tail_bound_K (n := n) hL h (by dsimp only [N₀] at hsm; omega)
    have hBC_conv : ((qK K : ℝ) ^ B * C_B + 16 * (L : ℝ) ^ 3) / (n : ℝ) ^ 2 ≤
        C_BC * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      dsimp only [C_BC]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul_of_nonneg_left hlog2_sq_le (by positivity)
    have hcomb : |liouvilleFullSpaceCorrK K h n| ≤
        (C_A_tot + C_BC) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      calc |liouvilleFullSpaceCorrK K h n|
          ≤ C_A_tot * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 +
              ((qK K : ℝ) ^ B * C_B / (n : ℝ) ^ 2 + 16 * (L : ℝ) ^ 3 / (n : ℝ) ^ 2) := by linarith
        _ = C_A_tot * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 +
              ((qK K : ℝ) ^ B * C_B + 16 * (L : ℝ) ^ 3) / (n : ℝ) ^ 2 := by ring
        _ ≤ C_A_tot * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 +
              C_BC * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := add_le_add le_rfl hBC_conv
        _ = (C_A_tot + C_BC) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
    exact hcomb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [show (0 : ℝ) ≤ C_fin by dsimp only [C_fin]; positivity])
        (sq_nonneg _)) (sq_nonneg _))

end GeneralChar2Field

end Char2Chowla.Part31a
