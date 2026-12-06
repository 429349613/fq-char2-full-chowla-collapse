import Char2Chowla.Part3EvenOrders2s
import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part9KernelMomentAndFullSpace
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part15bFinitePlaceEulerCollapse
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase
import Char2Chowla.Part23a1EvenOrder2sCosetCollapse

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset BigOperators

namespace Char2Chowla.Part23a2

/-!
# Part 23a2: Partial-Fraction Fibre Count & Concrete All-`c` Kernel-Moment Bound (Lemma 3.1)

This module formalizes over `(ZMod 2)[X]`:

1. `partial_fraction_zero_root_card_le_char2` — sharp characteristic-`2` zero-fibre bound
   `≤ 2s - 2` (Theorem 2.1(iii)).
2. `crtEquivSquarefree` — canonical CRT equivalence
   `degreeLT (ZMod 2) M.natDegree ≃ ∀ P : irredSupp M, AdjoinRoot P.1` for monic squarefree `M`.
3. `pfModM0`, `polarBilinMod_eq_pfModM0`, `partial_fraction_mod_M0_fibre_card_le` — lifting the
   partial-fraction fibre count (`≤ (2s)^{ω(M₀)}`) into `(ZMod 2)[X] / (M₀(h))`.
4. `polarBilinMod_ker_exists_Z`, `polarBilinMod_all_c_kernel_moment_bound` — concrete polynomial
   instantiation of Lemma 3.1 (`∑_{c mod M₀} |ker B_c| ≤ (1 + 3^{ω(M₀)}) 2^{deg M₀}`).
-/

/-! ## 1. Sharp characteristic-`2` zero-fibre partial-fraction root bound (`≤ 2s - 2`) -/

private lemma pfNumer_coeff_top_char2 {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
    {s : ℕ} (_hs : 1 ≤ s) (h : Fin (2 * s) → K) :
    (Part3.pfNumer h).coeff (2 * s - 1) = 0 := by
  unfold Part3.pfNumer
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j : Fin (2 * s),
      (∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (h i))).coeff (2 * s - 1) = 1 := by
    intro j
    have hmon : (∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (h i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (h i))
    have hdeg : (∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (h i))).natDegree =
        2 * s - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (h i))]
      simp [Finset.card_erase_of_mem]
    rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  rw [h2, zero_mul]

/-- **Sharp characteristic-`2` zero-fibre root-count bound (`≤ 2s - 2`, Theorem 2.1(iii)).**
Over any field `K` of characteristic `2`, the `X^{2s-1}` coefficient of `N_h(X)` is `2s = 0`, so
`∑_{j=1}^{2s} (r + h_j)⁻¹ = 0` has at most `2s - 2` non-pole solutions `r ∈ K`. -/
theorem partial_fraction_zero_root_card_le_char2 {K : Type*} [Field K] [DecidableEq K]
    [CharP K 2] (s : ℕ) (hs : 1 ≤ s) (h : Fin (2 * s) → K) (hinj : Function.Injective h)
    (S : Finset K)
    (hpoles : ∀ r ∈ S, ∀ j : Fin (2 * s), r + h j ≠ 0)
    (hsol : ∀ r ∈ S, (∑ j : Fin (2 * s), (r + h j)⁻¹) = 0) :
    S.card ≤ 2 * s - 2 := by
  have hm : 0 < 2 * s := by omega
  have hne : Part3.pfCleared h 0 ≠ 0 := Part3.pfCleared_ne_zero hm h hinj 0
  have hsub : S ⊆ (Part3.pfCleared h 0).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact Part3.pfCleared_isRoot_of_sum_inv_eq h 0 r (hpoles r hr) (hsol r hr)
  have hdeg : (Part3.pfCleared h 0).natDegree ≤ 2 * s - 2 := by
    have hcl : Part3.pfCleared h 0 = Part3.pfNumer h := by simp [Part3.pfCleared]
    rw [hcl, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases htop : n = 2 * s - 1
    · rw [htop]; exact pfNumer_coeff_top_char2 hs h
    · have hle : (Part3.pfNumer h).natDegree ≤ 2 * s - 1 := Part3.pfNumer_natDegree_le h
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  calc S.card ≤ (Part3.pfCleared h 0).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (Part3.pfCleared h 0).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Part3.pfCleared h 0).natDegree := Polynomial.card_roots' _
    _ ≤ 2 * s - 2 := hdeg

/-! ## 2. Canonical CRT bijection for squarefree moduli over `(ZMod 2)[X]` -/

private lemma mem_degreeLT_of_natDegree_lt {k : ℕ} {p : (ZMod 2)[X]} (h : p.natDegree < k) :
    p ∈ Polynomial.degreeLT (ZMod 2) k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma natDegree_lt_of_mem_degreeLT {k : ℕ} {p : (ZMod 2)[X]} (hk : 1 ≤ k)
    (h : p ∈ Polynomial.degreeLT (ZMod 2) k) : p.natDegree < k := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp; omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp h)

private lemma eq_zero_of_mem_degreeLT_zero {p : (ZMod 2)[X]}
    (h : p ∈ Polynomial.degreeLT (ZMod 2) 0) : p = 0 := by
  by_contra hne
  have h1 := Polynomial.mem_degreeLT.mp h
  rw [Polynomial.degree_eq_natDegree hne] at h1
  exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp h1)

private lemma card_degreeLT_zmod2 (n : ℕ) :
    Fintype.card (Polynomial.degreeLT (ZMod 2) n) = 2 ^ n := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma adjoinRoot_exists_mk (P : (ZMod 2)[X]) (z : AdjoinRoot P) :
    ∃ r : (ZMod 2)[X], z = AdjoinRoot.mk P r :=
  AdjoinRoot.induction_on P z (fun r => ⟨r, rfl⟩)

/-- Equivalence between `AdjoinRoot P` and `degreeLT (ZMod 2) P.natDegree` for monic `P` of
degree `≥ 1`. -/
noncomputable def adjoinRootEquivDegreeLT {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree) :
    AdjoinRoot P ≃ Polynomial.degreeLT (ZMod 2) P.natDegree where
  toFun z := ⟨AdjoinRoot.modByMonicHom hP z,
    mem_degreeLT_of_natDegree_lt (by
      obtain ⟨r, rfl⟩ := adjoinRoot_exists_mk P z
      rw [AdjoinRoot.modByMonicHom_mk]
      exact Polynomial.natDegree_modByMonic_lt r hP (Part11.ne_one_of_one_le_natDegree h1))⟩
  invFun f := AdjoinRoot.mk P f.1
  left_inv z := by
    obtain ⟨r, rfl⟩ := adjoinRoot_exists_mk P z
    change AdjoinRoot.mk P (AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P r)) = AdjoinRoot.mk P r
    rw [AdjoinRoot.modByMonicHom_mk]
    exact AdjoinRoot.mk_eq_mk.mpr ⟨-(r /ₘ P), by
      have hdiv := Polynomial.modByMonic_add_div r P
      linear_combination hdiv⟩
  right_inv f := by
    apply Subtype.ext
    change AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P f.1) = f.1
    rw [AdjoinRoot.modByMonicHom_mk]
    exact Part11.modByMonic_eq_self_of_natDegree_lt hP (natDegree_lt_of_mem_degreeLT h1 f.2)

@[instance_reducible]
noncomputable def fintypeAdjoinRoot {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree) :
    Fintype (AdjoinRoot P) :=
  Fintype.ofEquiv (Polynomial.degreeLT (ZMod 2) P.natDegree) (adjoinRootEquivDegreeLT hP h1).symm

lemma card_adjoinRoot {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree) :
    @Fintype.card (AdjoinRoot P) (fintypeAdjoinRoot hP h1) = 2 ^ P.natDegree := by
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRoot hP h1
  rw [Fintype.card_congr (adjoinRootEquivDegreeLT hP h1), card_degreeLT_zmod2]

lemma prime_mem_irredSupp_props {M P : (ZMod 2)[X]} (hP : P ∈ Part17a.irredSupp M) :
    Prime P ∧ Irreducible P ∧ P.Monic ∧ 1 ≤ P.natDegree := by
  have hPp : Prime P := Part17a.prime_of_mem_irredSupp hP
  have hIrr : Irreducible P := Part17a.irreducible_iff_prime_zmod2.mpr hPp
  have hMon : P.Monic := Part17a.monic_of_ne_zero hPp.ne_zero
  have hdeg : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hMon h0
    exact hPp.not_isUnit (h1 ▸ isUnit_one)
  exact ⟨hPp, hIrr, hMon, hdeg⟩

lemma sqfree_eq_prod_irredSupp {M : (ZMod 2)[X]} (hMne : M ≠ 0) (hMsq : Squarefree M) :
    M = ∏ P ∈ Part17a.irredSupp M, P := by
  have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hMne).mp hMsq
  calc M = ∏ P ∈ Part17a.irredSupp M, P ^ Part17a.mult M P := Part17a.eq_prod_irredSupp hMne
    _ = ∏ P ∈ Part17a.irredSupp M, P := by
        refine Finset.prod_congr rfl fun P hP => ?_
        have h1 : 1 ≤ Part17a.mult M P := Part17a.mult_pos_of_mem_irredSupp hP
        have h2 : Part17a.mult M P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup P
        rw [le_antisymm h2 h1, pow_one]

lemma isCoprime_of_distinct_primes {P Q : (ZMod 2)[X]} (hP : Prime P) (hQ : Prime Q)
    (hPQ : P ≠ Q) : IsCoprime P Q := by
  have hrel : IsRelPrime P Q := by
    rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hP.ne_zero]
    intro R hRP hRQ hR
    exact hPQ ((Part17a.prime_dvd_prime_eq hR hP hRP).symm.trans
      (Part17a.prime_dvd_prime_eq hR hQ hRQ))
  exact hrel.isCoprime

/-- **Canonical CRT bijection** `degreeLT (ZMod 2) M.natDegree ≃ ∀ P : irredSupp M, AdjoinRoot P.1`
for any monic squarefree polynomial `M : (ZMod 2)[X]`. -/
noncomputable def crtEquivSquarefree (M : (ZMod 2)[X]) (hMm : M.Monic) (hMsq : Squarefree M) :
    Polynomial.degreeLT (ZMod 2) M.natDegree ≃
      (∀ P : Part17a.irredSupp M, AdjoinRoot P.1) := by
  letI : ∀ P : Part17a.irredSupp M, Fintype (AdjoinRoot P.1) := fun P =>
    fintypeAdjoinRoot (prime_mem_irredSupp_props P.2).2.2.1 (prime_mem_irredSupp_props P.2).2.2.2
  let φ : Polynomial.degreeLT (ZMod 2) M.natDegree →
      (∀ P : Part17a.irredSupp M, AdjoinRoot P.1) :=
    fun f P => AdjoinRoot.mk P.1 f.1
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro f g hfg
      apply Subtype.ext
      have hdvdP : ∀ P ∈ Part17a.irredSupp M, P ∣ (f.1 - g.1) := fun P hP =>
        AdjoinRoot.mk_eq_mk.mp (congrFun hfg ⟨P, hP⟩)
      have hdvdProd : (∏ P ∈ Part17a.irredSupp M, P) ∣ (f.1 - g.1) :=
        Finset.prod_dvd_of_coprime
          (fun P hP Q hQ hPQ => isCoprime_of_distinct_primes
            (prime_mem_irredSupp_props hP).1 (prime_mem_irredSupp_props hQ).1 hPQ)
          hdvdP
      have hdvdM : M ∣ (f.1 - g.1) := by rwa [← sqfree_eq_prod_irredSupp hMm.ne_zero hMsq] at hdvdProd
      by_cases hM0 : M.natDegree = 0
      · have hf0 : f.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := hM0 ▸ f.2
        have hg0 : g.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := hM0 ▸ g.2
        rw [eq_zero_of_mem_degreeLT_zero hf0, eq_zero_of_mem_degreeLT_zero hg0]
      · by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvdM (sub_ne_zero.mpr hne)
        have hlt : (f.1 - g.1).natDegree < M.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le f.1 g.1)
            (max_lt (natDegree_lt_of_mem_degreeLT (by omega) f.2)
              (natDegree_lt_of_mem_degreeLT (by omega) g.2))
        omega
    · rw [card_degreeLT_zmod2, Fintype.card_pi]
      have hcardP : ∀ P : Part17a.irredSupp M, Fintype.card (AdjoinRoot P.1) = 2 ^ P.1.natDegree :=
        fun P => card_adjoinRoot (prime_mem_irredSupp_props P.2).2.2.1
          (prime_mem_irredSupp_props P.2).2.2.2
      simp_rw [hcardP]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hdegM : M.natDegree = ∑ P ∈ Part17a.irredSupp M, P.natDegree := by
        conv_lhs => rw [sqfree_eq_prod_irredSupp hMm.ne_zero hMsq]
        exact Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (prime_mem_irredSupp_props hP).2.2.1)
      rw [hdegM, ← Finset.sum_attach (Part17a.irredSupp M) (fun P => P.natDegree)]
      rfl
  exact Equiv.ofBijective φ hbij

lemma crtEquivSquarefree_apply {M : (ZMod 2)[X]} (hMm : M.Monic) (hMsq : Squarefree M)
    (f : Polynomial.degreeLT (ZMod 2) M.natDegree) (P : Part17a.irredSupp M) :
    crtEquivSquarefree M hMm hMsq f P = AdjoinRoot.mk P.1 f.1 := rfl

/-! ## 3. Partial-fraction map modulo `M₀(h)` and fibre bound `≤ (2s)^{ω(M₀)}` -/

lemma derivative_not_dvd_of_squarefree {M P : (ZMod 2)[X]} (hMne : M ≠ 0) (hMsq : Squarefree M)
    (hP : P ∈ Part17a.irredSupp M) : ¬ P ∣ derivative M := by
  have ⟨hPp, hIrr, hPm, hPdeg⟩ := prime_mem_irredSupp_props hP
  have hPder : ¬ P ∣ derivative P := by
    intro hd
    have hPder0 : derivative P = 0 := by
      by_contra hne
      have hlt : (derivative P).natDegree < P.natDegree := Polynomial.natDegree_derivative_lt (by omega)
      have hle : P.natDegree ≤ (derivative P).natDegree := Polynomial.natDegree_le_of_dvd hd hne
      omega
    obtain ⟨z, hz⟩ := Part17b.trE_ne_zero hPm hPdeg hIrr
    obtain ⟨r, rfl⟩ := adjoinRoot_exists_mk P z
    rw [Part17b.trE_mk hPm hPdeg, hPder0, zero_mul, Part11.resInf_zero] at hz
    exact hz rfl
  have hMfac : M = P * ∏ Q ∈ (Part17a.irredSupp M).erase P, Q := by
    conv_lhs => rw [sqfree_eq_prod_irredSupp hMne hMsq]
    exact (Finset.mul_prod_erase (Part17a.irredSupp M) (fun Q => Q) hP).symm
  set U := ∏ Q ∈ (Part17a.irredSupp M).erase P, Q
  have hPndvdU : ¬ P ∣ U := by
    intro hd
    obtain ⟨Q, hQ, hPQ⟩ := Part17a.prime_dvd_finset_prod hPp hd
    have hQmem := Finset.mem_erase.mp hQ
    exact hQmem.1.symm (Part17a.prime_dvd_prime_eq hPp (prime_mem_irredSupp_props hQmem.2).1 hPQ)
  intro hd
  rw [hMfac, derivative_mul] at hd
  have hd1 : P ∣ derivative P * U := by
    have h2 : P ∣ P * derivative U := ⟨derivative U, rfl⟩
    have h3 : derivative P * U = (derivative P * U + P * derivative U) - P * derivative U := by ring
    rw [h3]
    exact dvd_sub hd h2
  rcases hPp.dvd_or_dvd hd1 with h1 | h2
  · exact hPder h1
  · exact hPndvdU h2

private lemma exists_inv_mod_M (M A : (ZMod 2)[X]) (hcop : IsCoprime A M) :
    ∃ V : (ZMod 2)[X], M ∣ A * V - 1 := by
  obtain ⟨u, v, huv⟩ := hcop
  exact ⟨u, -v, by linear_combination huv⟩

private lemma modByMonic_mem_degreeLT {M : (ZMod 2)[X]} (hMm : M.Monic) (f : (ZMod 2)[X]) :
    f %ₘ M ∈ Polynomial.degreeLT (ZMod 2) M.natDegree := by
  by_cases h0 : M.natDegree = 0
  · have h1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hMm h0
    have hmod : f %ₘ M = 0 := by rw [h1, Polynomial.modByMonic_one]
    rw [hmod]; exact Submodule.zero_mem _
  · exact mem_degreeLT_of_natDegree_lt
      (Polynomial.natDegree_modByMonic_lt f hMm (Part11.ne_one_of_one_le_natDegree (by omega)))

private lemma dvd_sub_modByMonic (M f : (ZMod 2)[X]) : M ∣ f - f %ₘ M := by
  refine ⟨f /ₘ M, ?_⟩
  have := Polynomial.modByMonic_add_div f M
  linear_combination -this

open Classical in
/-- Canonical partial-fraction map `R₀ ↦ (M₁' · H · ∑_j (R₀ + h_j)⁻¹) mod M₀(h)` on
`degreeLT (ZMod 2) (M0 h F₁).natDegree`. -/
noncomputable def pfModM0 (s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X]) (F₁ : (ZMod 2)[X])
    (R₀ : Polynomial.degreeLT (ZMod 2) (Part23a1.M0 h F₁).natDegree) :
    Polynomial.degreeLT (ZMod 2) (Part23a1.M0 h F₁).natDegree :=
  let M₀ := Part23a1.M0 h F₁
  if hc : ∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀ then
    ⟨(derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
      ∑ j : Fin (2 * s), Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hc j))) %ₘ M₀,
      modByMonic_mem_degreeLT (Part23a1.M0_monic h F₁) _⟩
  else 0

/-- Compatibility of `polarWeight2sRed s h F₁ R` with `pfModM0 s h F₁ (R %ₘ M₀(h))`: on every
full-`F₁` coprime coset, the `M₀(h)`-part of the polar form depends solely on `R %ₘ M₀(h)`. -/
theorem polarBilinMod_eq_pfModM0 (k s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (F₁ R : (ZMod 2)[X]) (hF₁ : F₁ ≠ 0)
    (hcop : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁) :
    let M₀ := Part23a1.M0 h F₁
    let R₀ : Polynomial.degreeLT (ZMod 2) M₀.natDegree := ⟨R %ₘ M₀, modByMonic_mem_degreeLT (Part23a1.M0_monic h F₁) R⟩
    (∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀) ∧
    Part23a1.polarBilinMod k M₀ (Part23a1.polarWeight2sRed s h F₁ R) =
      Part23a1.polarBilinMod k M₀ (pfModM0 s h F₁ R₀).1 := by
  classical
  let M₀ := Part23a1.M0 h F₁
  have hM₀m : M₀.Monic := Part23a1.M0_monic h F₁
  have hM₀dvdF₁ : M₀ ∣ F₁ := by
    rw [Part17a.eq_sqfreePart_mul_sqfullPart hF₁, Part23a1.sqfreePart_eq_M0_mul_G0 h F₁]
    exact ⟨Part23a1.G0 h F₁ * Part17a.sqfullPart F₁, by ring⟩
  let R₀ : Polynomial.degreeLT (ZMod 2) M₀.natDegree := ⟨R %ₘ M₀, modByMonic_mem_degreeLT hM₀m R⟩
  have hRdiff : M₀ ∣ R - R₀.1 := dvd_sub_modByMonic M₀ R
  have hcop₀ : ∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀ := by
    intro j
    obtain ⟨u, v, huv⟩ := hcop j
    obtain ⟨t, ht⟩ := hM₀dvdF₁
    obtain ⟨q, hq⟩ := hRdiff
    refine ⟨u, v * t + u * q, ?_⟩
    have hRR : R = R₀.1 + M₀ * q := by linear_combination hq
    rw [hRR, ht] at huv
    linear_combination huv
  refine ⟨hcop₀, ?_⟩
  ext U V
  change Part11.resInf (derivative M₀ * Part23a1.polarWeight2sRed s h F₁ R *
      (U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1)) M₀ =
    Part11.resInf (derivative M₀ * (pfModM0 s h F₁ R₀).1 *
      (U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1)) M₀
  by_cases h0 : M₀.natDegree = 0
  · have h1 : M₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM₀m h0
    rw [h1]; unfold Part11.resInf; simp
  · refine Part17b.resInf_eq_of_dvd_sub hM₀m (by omega) ?_
    have hpw : Part23a1.polarWeight2sRed s h F₁ R =
        derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
          ∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j)) := by
      unfold Part23a1.polarWeight2sRed; rw [dite_eq_left hcop]
    have hpf : (pfModM0 s h F₁ R₀).1 =
        (derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
          ∑ j : Fin (2 * s), Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))) %ₘ M₀ := by
      unfold pfModM0; rw [dite_eq_left hcop₀]
    have hdiff_j : ∀ j : Fin (2 * s),
        M₀ ∣ Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j)) -
             Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j)) := by
      intro j
      set V1 := Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j))
      set V2 := Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))
      have hV1 : M₀ ∣ (R + h j) * V1 - 1 :=
        dvd_trans hM₀dvdF₁ (dvd_trans (dvd_pow_self F₁ (by decide : 2 ≠ 0))
          (Classical.choose_spec (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j))))
      have hV2 : M₀ ∣ (R₀.1 + h j) * V2 - 1 :=
        Classical.choose_spec (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))
      have hprod : M₀ ∣ (R₀.1 + h j) * (V1 - V2) := by
        have hid : (R₀.1 + h j) * (V1 - V2) =
            ((R + h j) * V1 - 1) - ((R₀.1 + h j) * V2 - 1) - (R - R₀.1) * V1 := by ring
        rw [hid]
        exact dvd_sub (dvd_sub hV1 hV2) (dvd_mul_of_dvd_left hRdiff V1)
      exact (hcop₀ j).isRelPrime.symm.dvd_of_dvd_mul_left hprod
    have hdiff_sum : M₀ ∣ Part23a1.polarWeight2sRed s h F₁ R - (pfModM0 s h F₁ R₀).1 := by
      rw [hpw, hpf]
      set W2 := derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
        ∑ j : Fin (2 * s), Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))
      have h1 : M₀ ∣ derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
          ∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j)) - W2 := by
        have hrew : derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
            (∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j))) - W2 =
            derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
              ∑ j : Fin (2 * s), (Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j)) -
                Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))) := by
          dsimp only [W2]; rw [Finset.sum_sub_distrib, mul_sub]
        rw [hrew]
        exact dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => hdiff_j j) _
      have h3 := dvd_add h1 (dvd_sub_modByMonic M₀ W2)
      have h4 : (derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
          ∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j)) -
          W2) + (W2 - W2 %ₘ M₀) =
          derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
          ∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j)) -
          W2 %ₘ M₀ := by ring
      rwa [h4] at h3
    have hfac : derivative M₀ * Part23a1.polarWeight2sRed s h F₁ R * (U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1) -
        derivative M₀ * (pfModM0 s h F₁ R₀).1 * (U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1) =
        (Part23a1.polarWeight2sRed s h F₁ R - (pfModM0 s h F₁ R₀).1) *
          (derivative M₀ * (U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1)) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hdiff_sum _

open Classical in
/-- **Partial-fraction fibre bound in `(ZMod 2)[X] / (M₀(h))`.**
For every `s ≥ 1`, `h : Fin (2 * s) → (ZMod 2)[X]`, `F₁ ≠ 0`, and any target
`c ∈ degreeLT (ZMod 2) (M0 h F₁).natDegree`, at most `(2s)^{ω(M₀(h))}` coprime residues `R₀`
modulo `M₀(h)` satisfy `pfModM0 s h F₁ R₀ = c`. -/
theorem partial_fraction_mod_M0_fibre_card_le
    (s : ℕ) (hs : 1 ≤ s) (h : Fin (2 * s) → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) (_hF₁ : F₁ ≠ 0)
    (c : Polynomial.degreeLT (ZMod 2) (Part23a1.M0 h F₁).natDegree) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Part23a1.M0 h F₁).natDegree)).filter
      (fun R₀ : Polynomial.degreeLT (ZMod 2) (Part23a1.M0 h F₁).natDegree =>
        (∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) (Part23a1.M0 h F₁)) ∧
        pfModM0 s h F₁ R₀ = c)).card ≤
      (2 * s) ^ (Part17a.irredSupp (Part23a1.M0 h F₁)).card := by
  let M₀ := Part23a1.M0 h F₁
  have hM₀m : M₀.Monic := Part23a1.M0_monic h F₁
  have hM₀sq : Squarefree M₀ := Part23a1.M0_squarefree h F₁
  let _ : ∀ P : Part17a.irredSupp M₀, Fact (Irreducible P.1) :=
    fun P => ⟨(prime_mem_irredSupp_props P.2).2.1⟩
  let _ : ∀ P : Part17a.irredSupp M₀, Fintype (AdjoinRoot P.1) := fun P =>
    fintypeAdjoinRoot (prime_mem_irredSupp_props P.2).2.2.1 (prime_mem_irredSupp_props P.2).2.2.2
  let e := crtEquivSquarefree M₀ hM₀m hM₀sq
  set M₁ := Part17a.sqfreePart F₁
  set H := Part17a.sqfullPart F₁
  have hα_ne : ∀ P : Part17a.irredSupp M₀, AdjoinRoot.mk P.1 (derivative M₁ * H) ≠ 0 := by
    intro P h0
    have hdvd : P.1 ∣ derivative M₁ * H := AdjoinRoot.mk_eq_zero.mp h0
    have hPp := (prime_mem_irredSupp_props P.2).1
    have hPdvdM₀ : P.1 ∣ M₀ := (Part17a.dvd_iff_mult_pos hPp (Part23a1.M0_ne_zero h F₁)).mpr
      (Part17a.mult_pos_of_mem_irredSupp P.2)
    have hPdvdM₁ : P.1 ∣ M₁ := dvd_trans hPdvdM₀ ⟨Part23a1.G0 h F₁, Part23a1.sqfreePart_eq_M0_mul_G0 h F₁⟩
    have hPmemM₁ : P.1 ∈ Part17a.irredSupp M₁ :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
        ((Part17a.dvd_iff_mult_pos hPp (Part17a.sqfreePart_ne_zero F₁)).mp hPdvdM₁))
    rcases hPp.dvd_or_dvd hdvd with h1 | h2
    · exact derivative_not_dvd_of_squarefree (Part17a.sqfreePart_ne_zero F₁)
        (Part17a.sqfreePart_squarefree F₁) hPmemM₁ h1
    · exact hPp.not_isUnit ((Part17a.isCoprime_sqfreePart_sqfullPart F₁).isRelPrime hPdvdM₁ h2)
  let T : ∀ P : Part17a.irredSupp M₀, Finset (AdjoinRoot P.1) := fun P =>
    Finset.univ.filter (fun r : AdjoinRoot P.1 =>
      (∀ j : Fin (2 * s), r + AdjoinRoot.mk P.1 (h j) ≠ 0) ∧
      (∑ j : Fin (2 * s), (r + AdjoinRoot.mk P.1 (h j))⁻¹) =
        AdjoinRoot.mk P.1 c.1 / AdjoinRoot.mk P.1 (derivative M₁ * H))
  have hT_le : ∀ P : Part17a.irredSupp M₀, (T P).card ≤ 2 * s := by
    intro P
    have hinjP : Function.Injective (fun j : Fin (2 * s) => AdjoinRoot.mk P.1 (h j)) := by
      intro i j hij; by_contra hne
      have hdvd : P.1 ∣ h i - h j := AdjoinRoot.mk_eq_mk.mp hij
      have hadd : h i - h j = h i + h j := by
        have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
        calc h i - h j = h i + h j - 2 * h j := by ring
          _ = h i + h j := by rw [h2, zero_mul, sub_zero]
      rw [hadd] at hdvd
      exact Part23a1.not_dvd_shift_add_of_mem_irredSupp_M0 P.2 hne hdvd
    exact Part3.partial_fraction_root_card_le_2s s hs (fun j => AdjoinRoot.mk P.1 (h j)) hinjP
      (AdjoinRoot.mk P.1 c.1 / AdjoinRoot.mk P.1 (derivative M₁ * H)) (T P)
      (fun r hr => (Finset.mem_filter.mp hr).2.1) (fun r hr => (Finset.mem_filter.mp hr).2.2)
  set S := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M₀.natDegree)).filter
    (fun R₀ : Polynomial.degreeLT (ZMod 2) M₀.natDegree =>
      (∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀) ∧ pfModM0 s h F₁ R₀ = c)
  have hmaps : ∀ R₀ ∈ S, e R₀ ∈ Fintype.piFinset T := by
    intro R₀ hR₀
    obtain ⟨hcop₀, hpf⟩ := (Finset.mem_filter.mp hR₀).2
    rw [Fintype.mem_piFinset]
    intro P
    have hPp := (prime_mem_irredSupp_props P.2).1
    have hPdvdM₀ : P.1 ∣ M₀ := (Part17a.dvd_iff_mult_pos hPp (Part23a1.M0_ne_zero h F₁)).mpr
      (Part17a.mult_pos_of_mem_irredSupp P.2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro j h0
      rw [crtEquivSquarefree_apply, ← map_add] at h0
      exact hPp.not_isUnit ((hcop₀ j).isRelPrime (AdjoinRoot.mk_eq_zero.mp h0) hPdvdM₀)
    · have hV : ∀ j : Fin (2 * s),
          AdjoinRoot.mk P.1 (Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))) =
            (e R₀ P + AdjoinRoot.mk P.1 (h j))⁻¹ := by
        intro j
        set Vj := Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))
        have hVj : P.1 ∣ (R₀.1 + h j) * Vj - 1 :=
          dvd_trans hPdvdM₀ (Classical.choose_spec (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j)))
        have hmk : AdjoinRoot.mk P.1 ((R₀.1 + h j) * Vj) = 1 := by
          have := AdjoinRoot.mk_eq_mk.mpr hVj; simpa using this
        rw [map_mul, map_add] at hmk
        exact eq_inv_of_mul_eq_one_right hmk
      have hpf_val : (pfModM0 s h F₁ R₀).1 = c.1 := congrArg Subtype.val hpf
      unfold pfModM0 at hpf_val
      rw [dite_eq_left hcop₀] at hpf_val
      set W := derivative M₁ * H *
        ∑ j : Fin (2 * s), Classical.choose (exists_inv_mod_M M₀ (R₀.1 + h j) (hcop₀ j))
      have hWmod : P.1 ∣ W - c.1 := by
        have h1 : M₀ ∣ W - W %ₘ M₀ := dvd_sub_modByMonic M₀ W
        have hpf_val' : W %ₘ M₀ = c.1 := hpf_val
        rw [hpf_val'] at h1
        exact dvd_trans hPdvdM₀ h1
      have hmkW : AdjoinRoot.mk P.1 W = AdjoinRoot.mk P.1 c.1 := AdjoinRoot.mk_eq_mk.mpr hWmod
      dsimp only [W] at hmkW
      rw [map_mul, map_sum] at hmkW
      simp_rw [hV] at hmkW
      exact (eq_div_iff_mul_eq (hα_ne P)).mpr (by rw [mul_comm, hmkW])
  calc S.card ≤ (Fintype.piFinset T).card :=
        Finset.card_le_card_of_injOn e hmaps (fun _ _ _ _ h => e.injective h)
    _ = ∏ P : Part17a.irredSupp M₀, (T P).card := Fintype.card_piFinset T
    _ ≤ ∏ _P : Part17a.irredSupp M₀, (2 * s) := Finset.prod_le_prod (fun P _ => hT_le P)
    _ = (2 * s) ^ (Part17a.irredSupp M₀).card := by simp

/-! ## 4. Concrete extended all-`c` kernel-moment bound (Lemma 3.1) -/

/-- Frobenius invariance of `resInf (M' · Q) M` for any monic `M` of degree `≥ 1`. -/
theorem resInf_deriv_mul_sq {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (Q : (ZMod 2)[X]) :
    Part11.resInf (derivative M * Q ^ 2) M = Part11.resInf (derivative M * Q) M := by
  have htr : ∀ A : (ZMod 2)[X],
      Part11.resInf (derivative M * A) M = Matrix.trace (Polynomial.aeval (Part11.companionMat M) A) :=
    fun A => by rw [Part11.resInf_eq_coeff h1, ← Part11.euler_trace_formula_companion hM h1]
  rw [htr, htr, map_pow, Part17b.trace_sq_eq]

/-- Every element modulo a monic squarefree polynomial `M` over `𝔽₂` is a square modulo `M`. -/
lemma exists_sq_mod_squarefree {M : (ZMod 2)[X]} (hMm : M.Monic) (hMsq : Squarefree M)
    (A : (ZMod 2)[X]) :
    ∃ Z₀ : (ZMod 2)[X], M ∣ Z₀ ^ 2 - A := by
  classical
  let _ : ∀ P : Part17a.irredSupp M, Fact (Irreducible P.1) :=
    fun P => ⟨(prime_mem_irredSupp_props P.2).2.1⟩
  let _ : ∀ P : Part17a.irredSupp M, Fintype (AdjoinRoot P.1) := fun P =>
    fintypeAdjoinRoot (prime_mem_irredSupp_props P.2).2.2.1 (prime_mem_irredSupp_props P.2).2.2.2
  have hsurj : ∀ P : Part17a.irredSupp M, Function.Surjective (fun x : AdjoinRoot P.1 => x ^ 2) := by
    intro P
    have hinj : Function.Injective (fun x : AdjoinRoot P.1 => x ^ 2) := by
      intro x y hxy
      have h2 : (2 : AdjoinRoot P.1) = 0 := by
        have h := map_ofNat (AdjoinRoot.mk P.1) 2
        have h0 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
        rw [h0, map_zero] at h; exact h.symm
      have hsq : (x - y) ^ 2 = 0 := by
        calc (x - y) ^ 2 = x ^ 2 - y ^ 2 - 2 * x * y + 2 * y ^ 2 := by ring
          _ = x ^ 2 - y ^ 2 := by rw [h2]; ring
          _ = 0 := sub_eq_zero.mpr hxy
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact Finite.injective_iff_surjective.mp hinj
  let e := crtEquivSquarefree M hMm hMsq
  let target : ∀ P : Part17a.irredSupp M, AdjoinRoot P.1 :=
    fun P => Classical.choose (hsurj P (AdjoinRoot.mk P.1 A))
  let Z₀ := (e.symm target).1
  refine ⟨Z₀, ?_⟩
  have hdvdProd : (∏ P ∈ Part17a.irredSupp M, P) ∣ Z₀ ^ 2 - A := by
    refine Finset.prod_dvd_of_coprime
      (fun P hP Q hQ hPQ => isCoprime_of_distinct_primes
        (prime_mem_irredSupp_props hP).1 (prime_mem_irredSupp_props hQ).1 hPQ) ?_
    intro P hP
    apply AdjoinRoot.mk_eq_mk.mp
    rw [map_pow]
    have heq : AdjoinRoot.mk P Z₀ = target ⟨P, hP⟩ := by
      change e (e.symm target) ⟨P, hP⟩ = target ⟨P, hP⟩
      rw [Equiv.apply_symm_apply]
    rw [heq]
    exact Classical.choose_spec (hsurj ⟨P, hP⟩ (AdjoinRoot.mk P A))
  rwa [← sqfree_eq_prod_irredSupp hMm.ne_zero hMsq] at hdvdProd

private lemma resInf_mul_degreeLT_zero_imp_degreeLT {M Z : (ZMod 2)[X]} {k : ℕ}
    (hMm : M.Monic) (hk : 1 ≤ k) (hkd : k ≤ M.natDegree)
    (hZ : Z ∈ Polynomial.degreeLT (ZMod 2) M.natDegree)
    (horth : ∀ V : Polynomial.degreeLT (ZMod 2) k, Part11.resInf (Z * V.1) M = 0) :
    Z ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - k) := by
  have h1 : 1 ≤ M.natDegree := by omega
  have hcoeff : ∀ j : ℕ, j < k → Z.coeff (M.natDegree - 1 - j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjk
      have hdegZ : Z.natDegree ≤ M.natDegree - 1 - j := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        by_cases hlt : n < M.natDegree
        · have hj' : M.natDegree - 1 - n < j := by omega
          have hidx : M.natDegree - 1 - (M.natDegree - 1 - n) = n := by omega
          have := ih (M.natDegree - 1 - n) hj' (by omega)
          rwa [hidx] at this
        · have hZlt : Z.natDegree < M.natDegree := natDegree_lt_of_mem_degreeLT h1 hZ
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hXj : (Polynomial.X : (ZMod 2)[X]) ^ j ∈ Polynomial.degreeLT (ZMod 2) k :=
        mem_degreeLT_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hjk)
      have h0 := horth ⟨Polynomial.X ^ j, hXj⟩
      rw [Part11.resInf_eq_coeff h1] at h0
      have hZXdeg : (Z * Polynomial.X ^ j).natDegree < M.natDegree := by
        rcases eq_or_ne Z 0 with rfl | hZne
        · simp; omega
        · rw [Polynomial.natDegree_mul hZne (pow_ne_zero j Polynomial.X_ne_zero),
            Polynomial.natDegree_X_pow]
          omega
      rw [Part11.modByMonic_eq_self_of_natDegree_lt hMm hZXdeg] at h0
      have hmulc : (Z * Polynomial.X ^ j).coeff (M.natDegree - 1) = Z.coeff (M.natDegree - 1 - j) := by
        have hidx : M.natDegree - 1 = (M.natDegree - 1 - j) + j := by omega
        rw [hidx, Polynomial.coeff_mul_X_pow]; congr 1; omega
      rwa [hmulc] at h0
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  by_cases hlt : n < M.natDegree
  · have := hcoeff (M.natDegree - 1 - n) (by omega)
    have hidx : M.natDegree - 1 - (M.natDegree - 1 - n) = n := by omega
    rwa [hidx] at this
  · have hZlt : Z.natDegree < M.natDegree := natDegree_lt_of_mem_degreeLT h1 hZ
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Exact kernel equation (eq. 3.2)** for `polarBilinMod k M c`:
if `U ∈ ker B_c|_{V_k}`, then there exists `Z ∈ V_{d₀ - k}` with
`(M')² (c U + c² U⁴) ≡ Z² (mod M)`. -/
theorem polarBilinMod_ker_exists_Z {M : (ZMod 2)[X]} {k : ℕ}
    (hMm : M.Monic) (hMsq : Squarefree M) (hk : 1 ≤ k) (hkd : k ≤ M.natDegree)
    (c : Polynomial.degreeLT (ZMod 2) M.natDegree)
    (U : Polynomial.degreeLT (ZMod 2) k)
    (hU : U ∈ LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M c.1))) :
    ∃ Z : Polynomial.degreeLT (ZMod 2) (M.natDegree - k),
      M ∣ Z.1 ^ 2 - (derivative M) ^ 2 * (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4) := by
  have h1 : 1 ≤ M.natDegree := by omega
  obtain ⟨Z₀, hZ₀⟩ := exists_sq_mod_squarefree hMm hMsq (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4)
  set Z := (derivative M * Z₀) %ₘ M
  have hZdeg : Z ∈ Polynomial.degreeLT (ZMod 2) M.natDegree := modByMonic_mem_degreeLT hMm _
  have hdiv : M ∣ Z - derivative M * Z₀ := by
    have h := dvd_sub_modByMonic M (derivative M * Z₀)
    have hneg : Z - derivative M * Z₀ = -(derivative M * Z₀ - Z) := by ring
    rw [hneg]; exact dvd_neg.mpr h
  have horth : ∀ V : Polynomial.degreeLT (ZMod 2) k, Part11.resInf (Z * V.1) M = 0 := by
    intro V
    have hBUV : Part23a1.polarBilinMod k M c.1 V U = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hU) V
    have hBUV' : Part11.resInf (derivative M * c.1 * (V.1 * U.1 ^ 2 + V.1 ^ 2 * U.1)) M = 0 := hBUV
    have hsplit : Part11.resInf (derivative M * c.1 * (V.1 * U.1 ^ 2 + V.1 ^ 2 * U.1)) M =
        Part11.resInf (derivative M * (c.1 * U.1 ^ 2 * V.1)) M +
        Part11.resInf (derivative M * (c.1 * U.1 * V.1 ^ 2)) M := by
      have hid : derivative M * c.1 * (V.1 * U.1 ^ 2 + V.1 ^ 2 * U.1) =
          derivative M * (c.1 * U.1 ^ 2 * V.1) + derivative M * (c.1 * U.1 * V.1 ^ 2) := by ring
      rw [hid, Part11.resInf_add]
    rw [hsplit, ← resInf_deriv_mul_sq hMm h1 (c.1 * U.1 ^ 2 * V.1), ← Part11.resInf_add] at hBUV'
    have hcomb : derivative M * (c.1 * U.1 ^ 2 * V.1) ^ 2 + derivative M * (c.1 * U.1 * V.1 ^ 2) =
        derivative M * ((c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4) * V.1 ^ 2) := by ring
    rw [hcomb] at hBUV'
    have hsub1 : M ∣ derivative M * (Z₀ * V.1) ^ 2 -
        derivative M * ((c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4) * V.1 ^ 2) := by
      have hid : derivative M * (Z₀ * V.1) ^ 2 -
          derivative M * ((c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4) * V.1 ^ 2) =
          (Z₀ ^ 2 - (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4)) * (derivative M * V.1 ^ 2) := by ring
      rw [hid]; exact dvd_mul_of_dvd_left hZ₀ _
    have hZ0V : Part11.resInf (derivative M * (Z₀ * V.1)) M = 0 := by
      rw [← resInf_deriv_mul_sq hMm h1 (Z₀ * V.1),
        Part17b.resInf_eq_of_dvd_sub hMm h1 hsub1, hBUV']
    have hsub2 : M ∣ Z * V.1 - derivative M * (Z₀ * V.1) := by
      have hid : Z * V.1 - derivative M * (Z₀ * V.1) = (Z - derivative M * Z₀) * V.1 := by ring
      rw [hid]; exact dvd_mul_of_dvd_left hdiv _
    rw [Part17b.resInf_eq_of_dvd_sub hMm h1 hsub2, hZ0V]
  refine ⟨⟨Z, resInf_mul_degreeLT_zero_imp_degreeLT hMm hk hkd hZdeg horth⟩, ?_⟩
  have hsq : M ∣ Z ^ 2 - (derivative M) ^ 2 * Z₀ ^ 2 := by
    have hid : Z ^ 2 - (derivative M) ^ 2 * Z₀ ^ 2 =
        (Z - derivative M * Z₀) * (Z + derivative M * Z₀) := by ring
    rw [hid]; exact dvd_mul_of_dvd_left hdiv _
  have hcomb : Z ^ 2 - (derivative M) ^ 2 * (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4) =
      (Z ^ 2 - (derivative M) ^ 2 * Z₀ ^ 2) +
      (derivative M) ^ 2 * (Z₀ ^ 2 - (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4)) := by ring
  rw [hcomb]
  exact dvd_add hsq (dvd_mul_of_dvd_right hZ₀ _)

open Classical in
private lemma card_div_degreeLT_le {M : (ZMod 2)[X]} (n : ℕ) (hM : M ≠ 0) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter
      (fun U : Polynomial.degreeLT (ZMod 2) n => M ∣ U.1)).card ≤
      2 ^ (n - M.natDegree) := by
  by_cases hle : n ≤ M.natDegree
  · have hsub : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter
        (fun U : Polynomial.degreeLT (ZMod 2) n => M ∣ U.1) ⊆ {0} := by
      intro U hU
      rw [Finset.mem_singleton]; apply Subtype.ext; change U.1 = 0
      by_contra hne
      have hdvd : M ∣ U.1 := (Finset.mem_filter.mp hU).2
      have h1 : M.natDegree ≤ U.1.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
      have h2 : U.1.natDegree < n := by
        have hpos : 1 ≤ n := by
          by_contra hz
          exact hne (eq_zero_of_mem_degreeLT_zero ((by omega : n = 0) ▸ U.2))
        exact natDegree_lt_of_mem_degreeLT hpos U.2
      omega
    calc _ ≤ ({0} : Finset (Polynomial.degreeLT (ZMod 2) n)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 ^ (n - M.natDegree) := Nat.one_le_pow _ _ (by decide)
  · push Not at hle
    let emb : Polynomial.degreeLT (ZMod 2) (n - M.natDegree) → Polynomial.degreeLT (ZMod 2) n :=
      fun Q => ⟨M * Q.1, by
        rcases eq_or_ne Q.1 0 with hQ0 | hQ0
        · rw [hQ0, mul_zero]; exact Submodule.zero_mem _
        · exact mem_degreeLT_of_natDegree_lt (by
            rw [Polynomial.natDegree_mul hM hQ0]
            have := natDegree_lt_of_mem_degreeLT (by omega) Q.2; omega)⟩
    have hsub : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter
        (fun U : Polynomial.degreeLT (ZMod 2) n => M ∣ U.1) ⊆ Finset.univ.image emb := by
      intro U hU
      obtain ⟨Q, hQ⟩ := (Finset.mem_filter.mp hU).2
      have hQmem : Q ∈ Polynomial.degreeLT (ZMod 2) (n - M.natDegree) := by
        rcases eq_or_ne Q 0 with rfl | hQ0
        · exact Submodule.zero_mem _
        · exact mem_degreeLT_of_natDegree_lt (by
            have hUdeg : U.1.natDegree < n := natDegree_lt_of_mem_degreeLT (by omega) U.2
            have hmul : U.1.natDegree = M.natDegree + Q.natDegree := by rw [hQ, Polynomial.natDegree_mul hM hQ0]
            omega)
      exact Finset.mem_image.mpr ⟨⟨Q, hQmem⟩, Finset.mem_univ _, Subtype.ext hQ.symm⟩
    calc _ ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (n - M.natDegree))).card := Finset.card_image_le
      _ = 2 ^ (n - M.natDegree) := card_degreeLT_zmod2 _

open Classical in
/-- Per-`(U, Z)` quadratic root count in `degreeLT d₀`: at most `2^{ω(M) - |T_U|} · 2^{deg g_U}`
elements `c ∈ degreeLT d₀` satisfy `(M')² (c U + c² U⁴) ≡ Z² (mod M)`. -/
private lemma card_c_for_U_Z_le {M : (ZMod 2)[X]} (hMm : M.Monic) (hMsq : Squarefree M)
    (U Z : (ZMod 2)[X]) :
    let TU := (Part17a.irredSupp M).filter (fun P => P ∣ U)
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M.natDegree)).filter
      (fun c : Polynomial.degreeLT (ZMod 2) M.natDegree =>
        M ∣ Z ^ 2 - (derivative M) ^ 2 * (c.1 * U + c.1 ^ 2 * U ^ 4))).card ≤
      2 ^ ((Part17a.irredSupp M).card - TU.card) * 2 ^ (∑ P ∈ TU, P.natDegree) := by
  set S_M := Part17a.irredSupp M
  set TU := S_M.filter (fun P => P ∣ U)
  let _ : ∀ P : S_M, Fact (Irreducible P.1) := fun P => ⟨(prime_mem_irredSupp_props P.2).2.1⟩
  let _ : ∀ P : S_M, Fintype (AdjoinRoot P.1) := fun P =>
    fintypeAdjoinRoot (prime_mem_irredSupp_props P.2).2.2.1 (prime_mem_irredSupp_props P.2).2.2.2
  let eCRT := crtEquivSquarefree M hMm hMsq
  let B_P : ∀ P : S_M, Finset (AdjoinRoot P.1) := fun P =>
    if P.1 ∈ TU then Finset.univ
    else Finset.univ.filter (fun x : AdjoinRoot P.1 =>
      (AdjoinRoot.mk P.1 (derivative M) ^ 2 * AdjoinRoot.mk P.1 U ^ 4) * x ^ 2 +
      (AdjoinRoot.mk P.1 (derivative M) ^ 2 * AdjoinRoot.mk P.1 U) * x +
      AdjoinRoot.mk P.1 Z ^ 2 = 0)
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M.natDegree)).filter
      (fun c : Polynomial.degreeLT (ZMod 2) M.natDegree =>
        M ∣ Z ^ 2 - (derivative M) ^ 2 * (c.1 * U + c.1 ^ 2 * U ^ 4)),
      eCRT c ∈ Fintype.piFinset B_P := by
    intro c hc
    have hdvd := (Finset.mem_filter.mp hc).2
    rw [Fintype.mem_piFinset]; intro P; dsimp only [B_P]
    split_ifs with hmem
    · exact Finset.mem_univ _
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hPp := (prime_mem_irredSupp_props P.2).1
      have hPdvdM : P.1 ∣ M := (Part17a.dvd_iff_mult_pos hPp hMm.ne_zero).mpr
        (Part17a.mult_pos_of_mem_irredSupp P.2)
      have hmk0 : AdjoinRoot.mk P.1 (Z ^ 2 - (derivative M) ^ 2 * (c.1 * U + c.1 ^ 2 * U ^ 4)) = 0 :=
        AdjoinRoot.mk_eq_zero.mpr (dvd_trans hPdvdM hdvd)
      have h2 : (2 : AdjoinRoot P.1) = 0 := by
        have h := map_ofNat (AdjoinRoot.mk P.1) 2
        have h0 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
        rw [h0, map_zero] at h; exact h.symm
      rw [map_sub, map_pow, map_mul, map_pow, map_add, map_mul, map_mul, map_pow, map_pow] at hmk0
      have hcr : eCRT c P = AdjoinRoot.mk P.1 c.1 := rfl
      rw [hcr]
      have heq : (AdjoinRoot.mk P.1 (derivative M) ^ 2 * AdjoinRoot.mk P.1 U ^ 4) * (AdjoinRoot.mk P.1 c.1) ^ 2 +
          (AdjoinRoot.mk P.1 (derivative M) ^ 2 * AdjoinRoot.mk P.1 U) * (AdjoinRoot.mk P.1 c.1) +
          AdjoinRoot.mk P.1 Z ^ 2 =
          (AdjoinRoot.mk P.1 Z ^ 2 - AdjoinRoot.mk P.1 (derivative M) ^ 2 *
            (AdjoinRoot.mk P.1 c.1 * AdjoinRoot.mk P.1 U +
              AdjoinRoot.mk P.1 c.1 ^ 2 * AdjoinRoot.mk P.1 U ^ 4)) +
          2 * (AdjoinRoot.mk P.1 (derivative M) ^ 2 *
            (AdjoinRoot.mk P.1 c.1 * AdjoinRoot.mk P.1 U +
              AdjoinRoot.mk P.1 c.1 ^ 2 * AdjoinRoot.mk P.1 U ^ 4)) := by ring
      rw [heq, hmk0, h2]; ring
  have hBP_le : ∀ P : S_M, (B_P P).card ≤ if P.1 ∈ TU then 2 ^ P.1.natDegree else 2 := by
    intro P; dsimp only [B_P]
    split_ifs with hmem
    · rw [Finset.card_univ, card_adjoinRoot (prime_mem_irredSupp_props P.2).2.2.1
        (prime_mem_irredSupp_props P.2).2.2.2]
    · have ha_ne : AdjoinRoot.mk P.1 (derivative M) ^ 2 * AdjoinRoot.mk P.1 U ^ 4 ≠ 0 := by
        refine mul_ne_zero (pow_ne_zero 2 ?_) (pow_ne_zero 4 ?_)
        · intro h0; exact derivative_not_dvd_of_squarefree hMm.ne_zero hMsq P.2 (AdjoinRoot.mk_eq_zero.mp h0)
        · intro h0; exact hmem (Finset.mem_filter.mpr ⟨P.2, AdjoinRoot.mk_eq_zero.mp h0⟩)
      exact Part9.quadratic_roots_card_le_two _ _ _ ha_ne
  calc _ ≤ (Fintype.piFinset B_P).card :=
        Finset.card_le_card_of_injOn eCRT hmaps (fun _ _ _ _ h => eCRT.injective h)
    _ = ∏ P : S_M, (B_P P).card := Fintype.card_piFinset B_P
    _ ≤ ∏ P : S_M, (if P.1 ∈ TU then 2 ^ P.1.natDegree else 2) :=
        Finset.prod_le_prod (fun P _ => hBP_le P)
    _ = ∏ P ∈ S_M, (if P ∈ TU then 2 ^ P.natDegree else 2) := by
        rw [← Finset.prod_attach S_M]; rfl
    _ = (∏ P ∈ S_M.filter (fun P => P ∈ TU), 2 ^ P.natDegree) *
        (∏ _P ∈ S_M.filter (fun P => P ∉ TU), 2) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S_M (fun P => P ∈ TU)]
        congr 1
        · exact Finset.prod_congr rfl fun P hP => ite_eq_left (Finset.mem_filter.mp hP).2
        · exact Finset.prod_congr rfl fun P hP => ite_eq_right (Finset.mem_filter.mp hP).2
    _ = 2 ^ (∑ P ∈ TU, P.natDegree) * 2 ^ (S_M.card - TU.card) := by
        have hsub : TU ⊆ S_M := Finset.filter_subset _ _
        have hf1 : S_M.filter (fun P => P ∈ TU) = TU := by
          ext P; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        have hf2 : (S_M.filter (fun P => P ∉ TU)).card = S_M.card - TU.card := by
          rw [show S_M.filter (fun P => P ∉ TU) = S_M \ TU by ext P; simp [Finset.mem_sdiff],
            Finset.card_sdiff_of_subset hsub]
        rw [hf1, Finset.prod_pow_eq_pow_sum, Finset.prod_const, hf2]
    _ = 2 ^ (S_M.card - TU.card) * 2 ^ (∑ P ∈ TU, P.natDegree) := mul_comm _ _

/-- **Concrete extended all-`c` kernel-moment bound (Lemma 3.1)** over `(ZMod 2)[X] / (M)`.
For any monic squarefree `M` of degree `d₀ ≥ 1` and `1 ≤ k ≤ d₀`:
`∑_{c ∈ degreeLT d₀} |ker (polarBilinMod k M c)| ≤ (1 + 3^{ω(M)}) · 2^{d₀}`. -/
theorem polarBilinMod_all_c_kernel_moment_bound {M : (ZMod 2)[X]} {k : ℕ}
    (hMm : M.Monic) (hMsq : Squarefree M) (hk : 1 ≤ k) (hkd : k ≤ M.natDegree) :
    (∑ c : Polynomial.degreeLT (ZMod 2) M.natDegree,
      Fintype.card (LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M c.1)))) ≤
      (1 + 3 ^ (Part17a.irredSupp M).card) * 2 ^ M.natDegree := by
  classical
  set d₀ := M.natDegree
  set S_M := Part17a.irredSupp M
  set om := S_M.card
  let e_om : S_M ≃ Fin om := Fintype.equivFinOfCardEq (by simp [om])
  set Vk_nz : Finset (Polynomial.degreeLT (ZMod 2) k) := Finset.univ.erase 0
  let ker_nz : Polynomial.degreeLT (ZMod 2) d₀ → Finset (Polynomial.degreeLT (ZMod 2) k) :=
    fun c => Vk_nz.filter (fun U => U ∈ LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M c.1)))
  let g_set : Polynomial.degreeLT (ZMod 2) k → Finset (Fin om) :=
    fun U => Finset.univ.filter (fun i : Fin om => (e_om.symm i).1 ∣ U.1)
  let deg_set : Finset (Fin om) → ℕ := fun T => ∑ i ∈ T, (e_om.symm i).1.natDegree
  have hprod_of_T : ∀ T : Finset (Fin om),
      (∏ i ∈ T, (e_om.symm i).1).Monic ∧ (∏ i ∈ T, (e_om.symm i).1).natDegree = deg_set T := fun T =>
    ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => (prime_mem_irredSupp_props (e_om.symm i).2).2.2.1),
     Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (prime_mem_irredSupp_props (e_om.symm i).2).2.2.1)⟩
  have hdiv_of_g : ∀ U : Polynomial.degreeLT (ZMod 2) k, ∀ T : Finset (Fin om),
      T ⊆ g_set U → (∏ i ∈ T, (e_om.symm i).1) ∣ U.1 := fun U T hT =>
    Finset.prod_dvd_of_coprime
      (fun i _ j _ hij => isCoprime_of_distinct_primes
        (prime_mem_irredSupp_props (e_om.symm i).2).1
        (prime_mem_irredSupp_props (e_om.symm j).2).1
        (fun h => hij (e_om.symm.injective (Subtype.ext h))))
      (fun i hi => (Finset.mem_filter.mp (hT hi)).2)
  have hfib : ∀ U ∈ Vk_nz,
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) d₀)).filter (fun c => U ∈ ker_nz c)).card ≤
        2 ^ (om - (g_set U).card) * 2 ^ max (deg_set (g_set U)) (d₀ - k) := by
    intro U _
    set TU := g_set U
    set gU := ∏ i ∈ TU, (e_om.symm i).1
    have hgUm := (hprod_of_T TU).1
    have hgUdeg : gU.natDegree = deg_set TU := (hprod_of_T TU).2
    set Zset := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d₀ - k))).filter
      (fun Z : Polynomial.degreeLT (ZMod 2) (d₀ - k) => gU ∣ Z.1)
    have hZcard : Zset.card ≤ 2 ^ (d₀ - k - deg_set TU) := by
      rw [← hgUdeg]; exact card_div_degreeLT_le (d₀ - k) hgUm.ne_zero
    let CforZ : Polynomial.degreeLT (ZMod 2) (d₀ - k) → Finset (Polynomial.degreeLT (ZMod 2) d₀) :=
      fun Z => Finset.univ.filter (fun c : Polynomial.degreeLT (ZMod 2) d₀ =>
        M ∣ Z.1 ^ 2 - (derivative M) ^ 2 * (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4))
    have hTU_eq : (S_M.filter (fun P => P ∣ U.1)).card = TU.card ∧
        (∑ P ∈ S_M.filter (fun P => P ∣ U.1), P.natDegree) = deg_set TU := by
      have hbij : ∀ (f : (ZMod 2)[X] → ℕ),
          (∑ P ∈ S_M.filter (fun P => P ∣ U.1), f P) = ∑ i ∈ TU, f (e_om.symm i).1 := fun f => by
        refine Finset.sum_bij (fun P hP => e_om ⟨P, (Finset.mem_filter.mp hP).1⟩) ?_ ?_ ?_ ?_
        · intro P hP
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa using (Finset.mem_filter.mp hP).2
        · intro a ha b hb hEq
          exact congrArg Subtype.val (e_om.injective hEq)
        · intro i hi
          exact ⟨(e_om.symm i).1, Finset.mem_filter.mpr ⟨(e_om.symm i).2, (Finset.mem_filter.mp hi).2⟩, by simp⟩
        · intro P hP; simp
      have h1 := hbij (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact ⟨h1, hbij Polynomial.natDegree⟩
    have hcov : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) d₀)).filter (fun c => U ∈ ker_nz c)) ⊆
        Zset.biUnion CforZ := by
      intro c hc
      have hUker := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2).2
      obtain ⟨Z, hZ⟩ := polarBilinMod_ker_exists_Z hMm hMsq hk hkd c U hUker
      have hZmem : Z ∈ Zset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.prod_dvd_of_coprime
          (fun i _ j _ hij => isCoprime_of_distinct_primes
            (prime_mem_irredSupp_props (e_om.symm i).2).1
            (prime_mem_irredSupp_props (e_om.symm j).2).1
            (fun h => hij (e_om.symm.injective (Subtype.ext h)))) ?_⟩
        intro i hi
        have hPp := (prime_mem_irredSupp_props (e_om.symm i).2).1
        have hPiU : (e_om.symm i).1 ∣ U.1 := (Finset.mem_filter.mp hi).2
        have hPdvdM : (e_om.symm i).1 ∣ M :=
          (Part17a.dvd_iff_mult_pos hPp hMm.ne_zero).mpr (Part17a.mult_pos_of_mem_irredSupp (e_om.symm i).2)
        have hZ2 : (e_om.symm i).1 ∣ Z.1 ^ 2 := by
          have h1 := dvd_trans hPdvdM hZ
          have h2 : (e_om.symm i).1 ∣ (derivative M) ^ 2 * (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4) := by
            have hfac : (derivative M) ^ 2 * (c.1 * U.1 + c.1 ^ 2 * U.1 ^ 4) =
                U.1 * ((derivative M) ^ 2 * (c.1 + c.1 ^ 2 * U.1 ^ 3)) := by ring
            rw [hfac]; exact dvd_mul_of_dvd_left hPiU _
          simpa using dvd_add h1 h2
        exact hPp.dvd_of_dvd_pow hZ2
      exact Finset.mem_biUnion.mpr ⟨Z, hZmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩⟩
    calc ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) d₀)).filter (fun c => U ∈ ker_nz c)).card
        ≤ (Zset.biUnion CforZ).card := Finset.card_le_card hcov
      _ ≤ ∑ Z ∈ Zset, (CforZ Z).card := Finset.card_biUnion_le
      _ ≤ ∑ _Z ∈ Zset, (2 ^ (om - TU.card) * 2 ^ deg_set TU) :=
          Finset.sum_le_sum fun Z _ => by
            have hb := card_c_for_U_Z_le hMm hMsq U.1 Z.1
            dsimp only at hb
            change (CforZ Z).card ≤ 2 ^ (om - (S_M.filter (fun P => P ∣ U.1)).card) *
              2 ^ (∑ P ∈ S_M.filter (fun P => P ∣ U.1), P.natDegree) at hb
            rwa [hTU_eq.1, hTU_eq.2] at hb
      _ = Zset.card * (2 ^ (om - TU.card) * 2 ^ deg_set TU) := by simp [Finset.sum_const]
      _ ≤ 2 ^ (d₀ - k - deg_set TU) * (2 ^ (om - TU.card) * 2 ^ deg_set TU) :=
          Nat.mul_le_mul_right _ hZcard
      _ = 2 ^ (om - TU.card) * (2 ^ deg_set TU * 2 ^ (d₀ - k - deg_set TU)) := by ring
      _ = 2 ^ (om - TU.card) * 2 ^ (deg_set TU + (d₀ - k - deg_set TU)) := by rw [← pow_add]
      _ = 2 ^ (om - TU.card) * 2 ^ max (deg_set TU) (d₀ - k) := by congr 2; omega
  have hmain := Part9.all_c_kernel_moment_bound
    (A0 := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) d₀)))
    (Vk := Vk_nz) (ker := ker_nz) (U0 := 0) (q := 2) (d0 := d₀) (k := k) (om := om)
    (g := g_set) (deg := deg_set) (by decide) hk hkd
    (fun c _ h0 => (Finset.mem_erase.mp (Finset.mem_filter.mp h0).1).1 rfl)
    (fun c _ => Finset.filter_subset _ _) hfib
    (fun U hU => by
      have hUne : U.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hU).1 (Subtype.ext h0)
      rw [← (hprod_of_T (g_set U)).2]
      exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd (hdiv_of_g U (g_set U) (Finset.Subset.refl _)) hUne)
        (natDegree_lt_of_mem_degreeLT hk U.2))
    (fun T => by
      have hsub : Vk_nz.filter (fun U => g_set U = T) ⊆
          (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) k)).filter
            (fun U : Polynomial.degreeLT (ZMod 2) k => (∏ i ∈ T, (e_om.symm i).1) ∣ U.1) := fun U hU =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv_of_g U T ((Finset.mem_filter.mp hU).2 ▸ Finset.Subset.refl _)⟩
      calc (Vk_nz.filter (fun U => g_set U = T)).card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ 2 ^ (k - (∏ i ∈ T, (e_om.symm i).1).natDegree) := card_div_degreeLT_le k (hprod_of_T T).1.ne_zero
        _ = 2 ^ (k - deg_set T) := by rw [(hprod_of_T T).2])
    (by rw [Finset.card_univ, card_degreeLT_zmod2])
  refine le_trans ?_ hmain
  refine Finset.sum_le_sum fun c _ => ?_
  have heq : Fintype.card (LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M c.1))) =
      (insert 0 (ker_nz c)).card := by
    rw [Fintype.card_subtype]; congr 1; ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ker_nz, Vk_nz, Finset.mem_erase]
    exact ⟨fun hU => if h0 : U = 0 then Or.inl h0 else Or.inr ⟨⟨h0, trivial⟩, hU⟩,
      fun h => h.elim (fun h0 => h0 ▸ Submodule.zero_mem _) (fun h1 => h1.2)⟩
  exact heq.le

end Char2Chowla.Part23a2
