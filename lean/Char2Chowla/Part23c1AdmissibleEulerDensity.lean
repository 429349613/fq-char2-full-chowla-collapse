import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part9KernelMomentAndFullSpace
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part23a2PartialFractionAndKernelMoment
import Char2Chowla.Part23a3RealDivisorMoment
import Char2Chowla.Part23b1GoodFibreAndMasterTwoTerm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset BigOperators

namespace Char2Chowla.Part23c1

/-!
# Part 23c1: Unconditional Corollary 1.4(i) — Simultaneous Squarefree Density & Euler Product

This module unconditionally formalizes Corollary 1.4(i) over `(ZMod 2)[X]`:

* `FamilyFmdAdm`, `nuH`, `eulerProdPartial`, `singularTerm`, `c2SingularSeries`.
* `singularTerm_abs_le`, `summable_singularTerm`, `singularSeries_tail_bound`.
* `c2SingularSeries_eq_euler_limit` — `lim_{N → ∞} ∏_{deg P ≤ N} (1 - ν_h(P) 2^{-2 deg P}) = c_2(h)`.
* `c2SingularSeries_pos` — strict positivity `c_2(h) > 0` for ALL `L ≥ 1` (zero local obstruction).
* `corollary_1_4_i_admissible_density` — `|F_{m, d}^{adm}(h)| / |F_{m, d}| = c_2(h) + O_L((d + 1)^L 2^{-d})`.
* `eventually_admissible_density_ge_half` — lower bound `|F_{m, ⌊θ m⌋}^{adm}| ≥ (c_2(h)/2) |F_{m, ⌊θ m⌋}|`.
-/

open Classical in
/-- Simultaneously squarefree subfamily `F_{m, d}^{adm}(h) ⊆ F_{m, d}(𝔽₂)`. -/
noncomputable def FamilyFmdAdm {L : ℕ} (m d : ℕ) (h : Fin L → (ZMod 2)[X]) :
    Finset (Part7.FamilyFmd m d) :=
  Finset.univ.filter (fun F => ∀ j : Fin L, Squarefree (F.1 + (h j) ^ 2))

open Classical in
/-- Local distinct-residue count `ν_h(P) = #{h_1 mod P, ..., h_L mod P}`. -/
noncomputable def nuH {L : ℕ} (h : Fin L → (ZMod 2)[X]) (P : (ZMod 2)[X]) : ℕ :=
  (Finset.univ.image (fun j : Fin L => h j %ₘ P)).card

lemma nuH_le_L {L : ℕ} (h : Fin L → (ZMod 2)[X]) (P : (ZMod 2)[X]) : nuH h P ≤ L := by
  unfold nuH
  exact Finset.card_image_le.trans (by simp)

lemma nuH_le_two_pow_deg {L : ℕ} (h : Fin L → (ZMod 2)[X]) {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPdeg : 1 ≤ P.natDegree) : nuH h P ≤ 2 ^ P.natDegree := by
  classical
  unfold nuH
  let f : (Fin L) → Polynomial.degreeLT (ZMod 2) P.natDegree := fun j =>
    ⟨h j %ₘ P, Part23b1.mem_degreeLT_of_natDegree_lt
      (Polynomial.natDegree_modByMonic_lt (h j) hPm (Part11.ne_one_of_one_le_natDegree hPdeg))⟩
  have hsub : Finset.univ.image (fun j : Fin L => h j %ₘ P) ⊆
      (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) P.natDegree)).image Subtype.val := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨f j, Finset.mem_univ _, rfl⟩
  calc (Finset.univ.image (fun j : Fin L => h j %ₘ P)).card
      ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) P.natDegree)).image Subtype.val).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) P.natDegree)).card := Finset.card_image_le
    _ = 2 ^ P.natDegree := Part23b1.card_degreeLT_zmod2 P.natDegree

/-- Partial Euler product `∏_{deg P ≤ N} (1 - ν_h(P) · 2^{-2 deg P})`. -/
noncomputable def eulerProdPartial {L : ℕ} (h : Fin L → (ZMod 2)[X]) (N : ℕ) : ℝ :=
  ∏ P ∈ Part23a3.monicIrredLe N, (1 - (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree))

/-- Degree-`k` term of the singular series:
`b_k(h) = ∑_{D ∈ MonicDeg k} μ(D) · (∏_{P ∈ irredSupp D} ν_h(P)) / 2^{2k}`. -/
noncomputable def singularTerm {L : ℕ} (h : Fin L → (ZMod 2)[X]) (k : ℕ) : ℝ :=
  ∑ D : Part7.MonicDeg k,
    (Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * k)

/-- Singular series `c_2(h) = ∑' k, b_k(h)`. -/
noncomputable def c2SingularSeries {L : ℕ} (h : Fin L → (ZMod 2)[X]) : ℝ :=
  ∑' k : ℕ, singularTerm h k

/-! ## 1. Absolute convergence, Euler product limit, and strict positivity -/

/-- Term bound `|b_k(h)| ≤ exp(L - 1) · (k + 1)^{L - 1} · 2^{-k}` for `L ≥ 1`. -/
theorem singularTerm_abs_le {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) (k : ℕ) :
    |singularTerm h k| ≤ Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k := by
  unfold singularTerm
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1 : |∑ D : Part7.MonicDeg k,
      (Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * k)| ≤
      (∑ D : Part7.MonicDeg k, (L : ℝ) ^ (Part17a.irredSupp D.1).card) / (2 : ℝ) ^ (2 * k) := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D _ => ?_)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k)), abs_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hmu : |(Part7.muZMod2 D.1 : ℝ)| ≤ 1 := by
      have hZ : |Part7.muZMod2 D.1| ≤ 1 := by
        by_cases hsq : Squarefree D.1
        · rw [Part7.mu_eq_pow_factors _ hsq]; simp
        · rw [Part7.mu_of_not_squarefree _ hsq]; simp
      rw [← Int.cast_abs]; exact_mod_cast hZ
    have hnu : |∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)| ≤ (L : ℝ) ^ (Part17a.irredSupp D.1).card := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun P _ => by exact_mod_cast nuH_le_L h P)
    exact (mul_le_mul hmu hnu (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 := Part23a3.sum_rpow_omega_monicDeg hL1 k
  have hrpow : ((k + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) ^ (L - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hL, Nat.cast_one]
  rw [hrpow] at h2
  calc |singularTerm h k|
      ≤ (∑ D : Part7.MonicDeg k, (L : ℝ) ^ (Part17a.irredSupp D.1).card) / (2 : ℝ) ^ (2 * k) := h1
    _ ≤ (Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (2 : ℝ) ^ k) / (2 : ℝ) ^ (2 * k) :=
        div_le_div_of_nonneg_right h2 (by positivity)
    _ = Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k := by
        rw [two_mul, pow_add, one_div, inv_pow]; field_simp

lemma summable_poly_half_pow (n : ℕ) :
    Summable (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n * (1 / 2 : ℝ) ^ t) := by
  have h1 : Summable (fun t : ℕ => ((t : ℝ) ^ n) * (1 / 2 : ℝ) ^ t) :=
    summable_pow_mul_geometric_of_norm_lt_one n (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hshift : Summable (fun t : ℕ => (((t + 1 : ℕ) : ℝ) ^ n) * (1 / 2 : ℝ) ^ (t + 1)) :=
    (summable_nat_add_iff 1).mpr h1
  exact (hshift.mul_left (2 : ℝ)).congr fun t => by rw [pow_succ]; ring

lemma summable_singularTerm {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) :
    Summable (singularTerm h) := by
  refine Summable.of_norm_bounded
    (g := fun k => Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k)
    (((summable_poly_half_pow (L - 1)).mul_left (Real.exp ((L : ℝ) - 1))).congr fun k => by ring)
    (fun k => by simpa [Real.norm_eq_abs] using singularTerm_abs_le hL h k)

/-- Tail bound `|c_2(h) - ∑_{k=0}^{d'} b_k(h)| ≤ C_tail(L) · (d' + 1)^{L - 1} · 2^{-d'}`. -/
lemma singularSeries_tail_bound {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) (d' : ℕ) :
    |c2SingularSeries h - ∑ k ∈ Finset.range (d' + 1), singularTerm h k| ≤
      (Real.exp ((L : ℝ) - 1) * (2 : ℝ) ^ (L - 1) *
        (∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ t)) *
        ((d' + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ d' := by
  have hs := summable_singularTerm hL h
  have hsub : c2SingularSeries h - ∑ k ∈ Finset.range (d' + 1), singularTerm h k =
      ∑' t : ℕ, singularTerm h (t + (d' + 1)) := by
    unfold c2SingularSeries; rw [← hs.sum_add_tsum_nat_add (d' + 1)]; ring
  rw [hsub]
  have hs_shift : Summable (fun t : ℕ => singularTerm h (t + (d' + 1))) :=
    (summable_nat_add_iff (d' + 1)).mpr hs
  have hs_maj : Summable (fun t : ℕ =>
      (Real.exp ((L : ℝ) - 1) * (2 : ℝ) ^ (L - 1) * ((d' + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ d') *
        (((t + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ t)) :=
    (summable_poly_half_pow (L - 1)).mul_left _
  have hpt : ∀ t : ℕ, ‖singularTerm h (t + (d' + 1))‖ ≤
      (Real.exp ((L : ℝ) - 1) * (2 : ℝ) ^ (L - 1) * ((d' + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ d') *
        (((t + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ t) := by
    intro t; rw [Real.norm_eq_abs]
    refine (singularTerm_abs_le hL h (t + (d' + 1))).trans ?_
    have hmul_le : ((t + (d' + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((d' + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : t + (d' + 1) + 1 ≤ 2 * (d' + 1) * (t + 1))
    have hpow_le : ((t + (d' + 1) + 1 : ℕ) : ℝ) ^ (L - 1) ≤
        (2 : ℝ) ^ (L - 1) * ((d' + 1 : ℕ) : ℝ) ^ (L - 1) * ((t + 1 : ℕ) : ℝ) ^ (L - 1) := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmul_le (L - 1)
    have hhalf_le : (1 / 2 : ℝ) ^ (t + (d' + 1)) ≤ (1 / 2 : ℝ) ^ d' * (1 / 2 : ℝ) ^ t := by
      rw [show t + (d' + 1) = (d' + t) + 1 by omega, pow_succ, pow_add]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ d' * (1 / 2 : ℝ) ^ t := by positivity
      linarith
    calc _ ≤ Real.exp ((L : ℝ) - 1) *
            ((2 : ℝ) ^ (L - 1) * ((d' + 1 : ℕ) : ℝ) ^ (L - 1) * ((t + 1 : ℕ) : ℝ) ^ (L - 1)) *
            ((1 / 2 : ℝ) ^ d' * (1 / 2 : ℝ) ^ t) := by gcongr
      _ = _ := by ring
  calc |∑' t : ℕ, singularTerm h (t + (d' + 1))|
      = ‖∑' t : ℕ, singularTerm h (t + (d' + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖singularTerm h (t + (d' + 1))‖ := norm_tsum_le_tsum_norm hs_shift.norm
    _ ≤ _ := hs_shift.norm.tsum_le_tsum hpt hs_maj
    _ = _ := by rw [tsum_mul_left]; ring

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi => by linarith [(hx i (Finset.mem_insert_of_mem hi)).2]
    have hsum_nn : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => (hx i (Finset.mem_insert_of_mem hi)).1
    nlinarith

/-- Squarefree product properties for any finite set `T` of monic irreducibles. -/
private lemma prod_irred_props {T : Finset (ZMod 2)[X]}
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    (∏ P ∈ T, P).Monic ∧ Squarefree (∏ P ∈ T, P) ∧
    (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree ∧
    Part17a.irredSupp (∏ P ∈ T, P) = T ∧
    (Part7.muZMod2 (∏ P ∈ T, P) : ℝ) = (-1 : ℝ) ^ T.card := by
  have hind : Squarefree (∏ P ∈ T, P) ∧
      Part17a.irredSupp (∏ P ∈ T, P) = T ∧
      (Part7.muZMod2 (∏ P ∈ T, P) : ℝ) = (-1 : ℝ) ^ T.card := by
    induction T using Finset.induction with
    | empty =>
      refine ⟨squarefree_one, ?_, ?_⟩
      · simp [Part17a.irredSupp]
      · rw [Finset.prod_empty, Finset.card_empty, pow_zero, Part7.mu_eq_pow_factors 1 squarefree_one]
        simp
    | @insert a s ha ih =>
      have ha_prop := hT a (Finset.mem_insert_self a s)
      have hs_prop : ∀ P ∈ s, P.Monic ∧ Irreducible P :=
        fun P hP => hT P (Finset.mem_insert_of_mem hP)
      obtain ⟨hs_sq, hs_supp, hs_mu⟩ := ih hs_prop
      have ha_mon := ha_prop.1
      have ha_irr := ha_prop.2
      have ha_pr : Prime a := Part17a.irreducible_iff_prime_zmod2.mp ha_irr
      have hs_mon : (∏ P ∈ s, P).Monic := Polynomial.monic_prod_of_monic s id (fun P hP => (hs_prop P hP).1)
      have hcop : IsRelPrime a (∏ P ∈ s, P) := by
        rw [ha_irr.isRelPrime_iff_not_dvd]
        intro hdvd
        have hmem : a ∈ Part17a.irredSupp (∏ P ∈ s, P) :=
          Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
            ((Part17a.dvd_iff_mult_pos ha_pr hs_mon.ne_zero).mp hdvd))
        rw [hs_supp] at hmem
        exact ha hmem
      have hnorm_a : normalize a = a := by
        obtain ⟨u, hu⟩ := normalize_associated a
        have hu1 : (u : (ZMod 2)[X]) = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero (Part17a.monic_of_ne_zero u.ne_zero)
            (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
        simpa [hu1] using hu
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hmul_sq : Squarefree (a * ∏ P ∈ s, P) := by
        rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors (mul_ne_zero ha_mon.ne_zero hs_mon.ne_zero),
          UniqueFactorizationMonoid.normalizedFactors_mul ha_mon.ne_zero hs_mon.ne_zero,
          UniqueFactorizationMonoid.normalizedFactors_irreducible ha_irr, hnorm_a,
          Multiset.nodup_add]
        refine ⟨Multiset.nodup_singleton a,
          (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hs_mon.ne_zero).mp hs_sq,
          Multiset.disjoint_left.mpr fun {q} hqa hqs => ?_⟩
        have hqeq : q = a := Multiset.mem_singleton.mp hqa
        subst hqeq
        exact ha (hs_supp ▸ Multiset.mem_toFinset.mpr hqs)
      refine ⟨hmul_sq, ?_, ?_⟩
      · ext Q
        simp only [Part17a.irredSupp, Multiset.mem_toFinset, Finset.mem_insert]
        rw [UniqueFactorizationMonoid.normalizedFactors_mul ha_mon.ne_zero hs_mon.ne_zero,
          Multiset.mem_add, UniqueFactorizationMonoid.normalizedFactors_irreducible ha_irr,
          Multiset.mem_singleton, hnorm_a]
        have hQs : Q ∈ UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ s, P) ↔ Q ∈ s := by
          rw [← Multiset.mem_toFinset, show (UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ s, P)).toFinset = s from hs_supp]
        exact or_congr_right hQs
      · rw [Part7.mu_mul_coprime _ _ hcop, Part7.mu_irreducible _ ha_irr, Int.cast_mul,
          hs_mu, pow_succ']; push_cast; ring
  have hTmon : (∏ P ∈ T, P).Monic := Polynomial.monic_prod_of_monic T id (fun P hP => (hT P hP).1)
  have hTdeg : (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T id (fun P hP => (hT P hP).1)
  exact ⟨hTmon, hind.1, hTdeg, hind.2.1, hind.2.2⟩

/-- Distance between the `N`-th partial Euler product and the `N`-th partial singular series. -/
private lemma eulerProdPartial_sub_partial_sum_le {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) (N : ℕ) :
    |eulerProdPartial h N - ∑ k ∈ Finset.range (N + 1), singularTerm h k| ≤
      ∑' t : ℕ, (Real.exp ((L : ℝ) - 1) * ((t + (N + 1) + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ (t + (N + 1))) := by
  classical
  set S := Part23a3.monicIrredLe N
  have hS_irred : ∀ T ∈ S.powerset, ∀ P ∈ T, P.Monic ∧ Irreducible P := fun T hT P hP =>
    let ⟨h1, h2, _⟩ := Part23a3.mem_monicIrredLe_iff.mp ((Finset.mem_powerset.mp hT) hP)
    ⟨h1, h2⟩
  have hexp : eulerProdPartial h N =
      ∑ T ∈ S.powerset,
        ((-1 : ℝ) ^ T.card * (∏ P ∈ T, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * ∑ P ∈ T, P.natDegree)) := by
    unfold eulerProdPartial
    have h1 : ∏ P ∈ S, (1 - (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree)) =
        ∏ P ∈ S, ((-(nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree)) + 1) :=
      Finset.prod_congr rfl fun P _ => by ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    have h2 : (∏ P ∈ T, (-(nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree))) =
        (∏ P ∈ T, ((-1 : ℝ) * (nuH h P : ℝ))) / ∏ P ∈ T, (2 : ℝ) ^ (2 * P.natDegree) := by
      rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun P _ => by ring
    rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have hdeg_le_eq :
      (∑ T ∈ S.powerset.filter (fun T => (∑ P ∈ T, P.natDegree) ≤ N),
        ((-1 : ℝ) ^ T.card * (∏ P ∈ T, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * ∑ P ∈ T, P.natDegree))) =
      ∑ k ∈ Finset.range (N + 1), singularTerm h k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N + 1))
      (g := fun T : Finset (ZMod 2)[X] => ∑ P ∈ T, P.natDegree)
      (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold singularTerm
    have hsq_only : (∑ D : Part7.MonicDeg k,
        (Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * k)) =
        ∑ D ∈ (Finset.univ : Finset (Part7.MonicDeg k)).filter (fun D => Squarefree D.1),
          (Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * k) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun D _ => ?_
      split_ifs with hsq
      · rfl
      · rw [Part7.mu_of_not_squarefree _ hsq]; simp
    rw [hsq_only]
    refine Finset.sum_bij (fun T hT =>
        (⟨∏ P ∈ T, P,
          (prod_irred_props (hS_irred T (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)).1,
          (prod_irred_props (hS_irred T (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)).2.2.1.trans
            (Finset.mem_filter.mp hT).2⟩ : Part7.MonicDeg k))
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (prod_irred_props (hS_irred T (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)).2.1⟩)
      (fun T1 h1 T2 h2 hEq => by
        have hp1 := prod_irred_props (hS_irred T1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1)
        have hp2 := prod_irred_props (hS_irred T2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)
        have hval : (∏ P ∈ T1, P) = ∏ P ∈ T2, P := congrArg Subtype.val hEq
        rw [← hp1.2.2.2.1, ← hp2.2.2.2.1, hval])
      (fun D hD => by
        have hDsq := (Finset.mem_filter.mp hD).2
        have hsub : Part17a.irredSupp D.1 ⊆ S := fun P hP => by
          have ⟨hPp, hIrr, hPm, _⟩ := Part23a2.prime_mem_irredSupp_props hP
          have hle := Polynomial.natDegree_le_of_dvd
            ((Part17a.dvd_iff_mult_pos hPp D.2.1.ne_zero).mpr (Part17a.mult_pos_of_mem_irredSupp hP)) D.2.1.ne_zero
          rw [D.2.2] at hle; exact Part23a3.mem_monicIrredLe_iff.mpr ⟨hPm, hIrr, by omega⟩
        have hprod := (Part23a2.sqfree_eq_prod_irredSupp D.2.1.ne_zero hDsq).symm
        have hdeg : ∑ P ∈ Part17a.irredSupp D.1, P.natDegree = k := by
          have := congrArg Polynomial.natDegree hprod
          rw [D.2.2, Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (Part23a2.prime_mem_irredSupp_props hP).2.2.1)] at this
          exact this
        exact ⟨Part17a.irredSupp D.1, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, by omega⟩, hdeg⟩, Subtype.ext hprod⟩)
      (fun T hT => by
        have hp := prod_irred_props (hS_irred T (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)
        dsimp only
        rw [hp.2.2.2.1, hp.2.2.2.2, (Finset.mem_filter.mp hT).2])
  have hsplit : eulerProdPartial h N - ∑ k ∈ Finset.range (N + 1), singularTerm h k =
      ∑ T ∈ S.powerset.filter (fun T => ¬ (∑ P ∈ T, P.natDegree) ≤ N),
        ((-1 : ℝ) ^ T.card * (∏ P ∈ T, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * ∑ P ∈ T, P.natDegree)) := by
    rw [hexp, ← hdeg_le_eq, ← Finset.sum_filter_add_sum_filter_not S.powerset
      (fun T => (∑ P ∈ T, P.natDegree) ≤ N)]; ring
  rw [hsplit]
  set Big := S.powerset.filter (fun T => ¬ (∑ P ∈ T, P.natDegree) ≤ N)
  set M := Big.sup (fun T => ∑ P ∈ T, P.natDegree)
  have habs_le :
      |∑ T ∈ Big, ((-1 : ℝ) ^ T.card * (∏ P ∈ T, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * ∑ P ∈ T, P.natDegree))| ≤
      ∑ k ∈ Finset.Icc (N + 1) M, (Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (N + 1) M)
      (g := fun T => ∑ P ∈ T, P.natDegree)
      (fun T hT => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hT).2; omega,
        Finset.le_sup (f := fun T => ∑ P ∈ T, P.natDegree) hT⟩)]
    refine Finset.sum_le_sum fun k _ => ?_
    let emb : {T : Finset (ZMod 2)[X] // T ∈ Big.filter (fun T => (∑ P ∈ T, P.natDegree) = k)} →
        Part7.MonicDeg k := fun x =>
      ⟨∏ P ∈ x.1, P,
        (prod_irred_props (hS_irred x.1 (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1)).1,
        (prod_irred_props (hS_irred x.1 (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1)).2.2.1.trans
          (Finset.mem_filter.mp x.2).2⟩
    have hinj_e : Function.Injective emb := by
      rintro ⟨T1, h1⟩ ⟨T2, h2⟩ hEq
      have hp1 := prod_irred_props (hS_irred T1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1)
      have hp2 := prod_irred_props (hS_irred T2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)
      apply Subtype.ext
      change T1 = T2
      have hval : (∏ P ∈ T1, P) = ∏ P ∈ T2, P := congrArg Subtype.val hEq
      rw [← hp1.2.2.2.1, ← hp2.2.2.2.1, hval]
    have hstep : (∑ T ∈ Big.filter (fun T => (∑ P ∈ T, P.natDegree) = k),
          |(-1 : ℝ) ^ T.card * (∏ P ∈ T, (nuH h P : ℝ)) / (2 : ℝ) ^ (2 * ∑ P ∈ T, P.natDegree)|) ≤
        (∑ D : Part7.MonicDeg k, (L : ℝ) ^ (Part17a.irredSupp D.1).card) / (2 : ℝ) ^ (2 * k) := by
      rw [Finset.sum_div]
      calc _ ≤ ∑ T ∈ Big.filter (fun T => (∑ P ∈ T, P.natDegree) = k), (L : ℝ) ^ T.card / (2 : ℝ) ^ (2 * k) := by
            refine Finset.sum_le_sum fun T hT => ?_
            rw [(Finset.mem_filter.mp hT).2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k)),
              abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun P _ => by exact_mod_cast nuH_le_L h P)
        _ = ∑ x : {T // T ∈ Big.filter (fun T => (∑ P ∈ T, P.natDegree) = k)},
              (L : ℝ) ^ (Part17a.irredSupp (emb x).1).card / (2 : ℝ) ^ (2 * k) := by
            rw [← Finset.sum_coe_sort (Big.filter (fun T => (∑ P ∈ T, P.natDegree) = k))]
            refine Finset.sum_congr rfl fun x _ => by
              have hp := prod_irred_props (hS_irred x.1 (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1)
              dsimp only [emb]; rw [hp.2.2.2.1]
        _ = ∑ D ∈ Finset.univ.image emb, (L : ℝ) ^ (Part17a.irredSupp D.1).card / (2 : ℝ) ^ (2 * k) :=
            (Finset.sum_image (f := fun D : Part7.MonicDeg k =>
              (L : ℝ) ^ (Part17a.irredSupp D.1).card / (2 : ℝ) ^ (2 * k)) (fun _ _ _ _ h => hinj_e h)).symm
        _ ≤ ∑ D : Part7.MonicDeg k, (L : ℝ) ^ (Part17a.irredSupp D.1).card / (2 : ℝ) ^ (2 * k) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    refine hstep.trans ?_
    have h2 := Part23a3.sum_rpow_omega_monicDeg (by exact_mod_cast hL : (1 : ℝ) ≤ (L : ℝ)) k
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) ^ (L - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hL, Nat.cast_one]
    rw [hrpow] at h2
    calc _ ≤ (Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (2 : ℝ) ^ k) / (2 : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ = Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k := by
          rw [two_mul, pow_add, one_div, inv_pow]; field_simp
  refine habs_le.trans ?_
  have hs_maj : Summable (fun t : ℕ =>
      Real.exp ((L : ℝ) - 1) * ((t + (N + 1) + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ (t + (N + 1))) :=
    ((summable_nat_add_iff (N + 1)).mpr ((summable_poly_half_pow (L - 1)).mul_left (Real.exp ((L : ℝ) - 1)))).congr
      fun t => by ring
  have hfin_eq : (∑ k ∈ Finset.Icc (N + 1) M,
      (Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k)) =
      ∑ t ∈ Finset.range (M + 1 - (N + 1)),
        (Real.exp ((L : ℝ) - 1) * ((t + (N + 1) + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ (t + (N + 1))) := by
    refine Finset.sum_bij (fun k _ => k - (N + 1))
      (fun k hk => Finset.mem_range.mpr (by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega))
      (fun a ha b hb hab => by have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
      (fun t ht => ⟨t + (N + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
      (fun k hk => by have h1 := (Finset.mem_Icc.mp hk).1; rw [show k - (N + 1) + (N + 1) = k by omega])
  rw [hfin_eq]
  exact hs_maj.sum_le_tsum _ (fun _ _ => by positivity)

/-- **Euler product identification**: the partial Euler products
`∏_{deg P ≤ N} (1 - ν_h(P) · 2^{-2 deg P})` converge to `c_2(h)` as `N → ∞`. -/
theorem c2SingularSeries_eq_euler_limit {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) :
    Filter.Tendsto (eulerProdPartial h) Filter.atTop (nhds (c2SingularSeries h)) := by
  have hS_tendsto : Filter.Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), singularTerm h k)
      Filter.atTop (nhds (c2SingularSeries h)) :=
    (summable_singularTerm hL h).hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have htail_zero : Filter.Tendsto (fun N =>
      ∑' t : ℕ, (Real.exp ((L : ℝ) - 1) * ((t + (N + 1) + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ (t + (N + 1))))
      Filter.atTop (nhds 0) := by
    have hs_all : Summable (fun k : ℕ => Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k) :=
      ((summable_poly_half_pow (L - 1)).mul_left (Real.exp ((L : ℝ) - 1))).congr fun k => by ring
    have heq : (fun N => ∑' t : ℕ, (Real.exp ((L : ℝ) - 1) * ((t + (N + 1) + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ (t + (N + 1)))) =
        fun N => (∑' k : ℕ, (Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k)) -
          ∑ k ∈ Finset.range (N + 1), (Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k) := by
      funext N; have := hs_all.sum_add_tsum_nat_add (N + 1); linarith
    rw [heq]
    have ht := hs_all.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, (Real.exp ((L : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ k))).sub ht
    simpa [sub_self] using hsub
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hS_tendsto) (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp htail_zero) (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have h1 := hN1 N (le_trans (le_max_left _ _) hN)
  have h2 := hN2 N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq] at h1 h2
  rw [sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at h2
  have h3 := eulerProdPartial_sub_partial_sum_le hL h N
  have htri : |eulerProdPartial h N - c2SingularSeries h| ≤
      |eulerProdPartial h N - ∑ k ∈ Finset.range (N + 1), singularTerm h k| +
      |∑ k ∈ Finset.range (N + 1), singularTerm h k - c2SingularSeries h| := by
    calc |eulerProdPartial h N - c2SingularSeries h|
        = |(eulerProdPartial h N - ∑ k ∈ Finset.range (N + 1), singularTerm h k) +
           (∑ k ∈ Finset.range (N + 1), singularTerm h k - c2SingularSeries h)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- **Unconditional strict positivity of `c_2(h)` (Corollary 1.4(i))**, valid for ALL `L ≥ 1`
(including `L ≥ 2`, zero local obstruction!). -/
theorem c2SingularSeries_pos {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) :
    0 < c2SingularSeries h := by
  set N₀ := 2 * L + 1
  have h2N0 : 2 * L ≤ 2 ^ N₀ := by have hlt : N₀ < 2 ^ N₀ := Nat.lt_two_pow_self; omega
  have hE0_pos : 0 < eulerProdPartial h N₀ := by
    unfold eulerProdPartial
    refine Finset.prod_pos fun P hP => ?_
    have ⟨hPm, hIrr, _⟩ := Part23a3.mem_monicIrredLe_iff.mp hP
    have hPdeg : 1 ≤ P.natDegree := by
      by_contra hlt; exact hIrr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
    exact (Part9.admissible_euler_factor_pos (by decide : 2 ≤ 2) hPdeg
      (nuH_le_two_pow_deg h hPm hPdeg)).2
  have hlow : ∀ N ≥ N₀, eulerProdPartial h N₀ / 2 ≤ eulerProdPartial h N := by
    intro N hN
    have hsub : Part23a3.monicIrredLe N₀ ⊆ Part23a3.monicIrredLe N := fun P hP => by
      have ⟨h1, h2, h3⟩ := Part23a3.mem_monicIrredLe_iff.mp hP
      exact Part23a3.mem_monicIrredLe_iff.mpr ⟨h1, h2, le_trans h3 hN⟩
    have hsplit : eulerProdPartial h N =
        eulerProdPartial h N₀ *
          ∏ P ∈ Part23a3.monicIrredLe N \ Part23a3.monicIrredLe N₀,
            (1 - (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree)) := by
      unfold eulerProdPartial; rw [mul_comm, Finset.prod_sdiff hsub]
    rw [hsplit]
    have htail_ge : (1 / 2 : ℝ) ≤
        ∏ P ∈ Part23a3.monicIrredLe N \ Part23a3.monicIrredLe N₀,
          (1 - (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree)) := by
      have h01 : ∀ P ∈ Part23a3.monicIrredLe N \ Part23a3.monicIrredLe N₀,
          0 ≤ (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree) ∧
          (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree) ≤ 1 := by
        intro P hP
        have ⟨hPm, hIrr, _⟩ := Part23a3.mem_monicIrredLe_iff.mp (Finset.sdiff_subset hP)
        have hPdeg : 1 ≤ P.natDegree := by
          by_contra hlt; exact hIrr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
        exact ⟨by positivity, by linarith [(Part9.admissible_euler_factor_pos (by decide : 2 ≤ 2) hPdeg
          (nuH_le_two_pow_deg h hPm hPdeg)).2]⟩
      refine le_trans ?_ (one_sub_sum_le_prod_one_sub _ _ h01)
      set T := Part23a3.monicIrredLe N \ Part23a3.monicIrredLe N₀
      have hsum_le : (∑ P ∈ T, (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree)) ≤ 1 / 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (N₀ + 1) N)
          (g := Polynomial.natDegree) (fun P hP => by
            have h1 := (Part23a3.mem_monicIrredLe_iff.mp (Finset.mem_sdiff.mp hP).1).2.2
            have h2 : ¬ P.natDegree ≤ N₀ := fun hle => (Finset.mem_sdiff.mp hP).2 (Part23a3.mem_monicIrredLe_iff.mpr
              ⟨(Part23a3.mem_monicIrredLe_iff.mp (Finset.mem_sdiff.mp hP).1).1,
               (Part23a3.mem_monicIrredLe_iff.mp (Finset.mem_sdiff.mp hP).1).2.1, hle⟩)
            exact Finset.mem_Icc.mpr ⟨by omega, h1⟩)]
        have hlayer : ∀ k ∈ Finset.Icc (N₀ + 1) N,
            (∑ P ∈ T.filter (fun P => P.natDegree = k), (nuH h P : ℝ) / (2 : ℝ) ^ (2 * P.natDegree)) ≤
              (L : ℝ) * (1 / 2 : ℝ) ^ k := by
          intro k _
          have hcard : (T.filter (fun P => P.natDegree = k)).card ≤ 2 ^ k := by
            let emb : {P : (ZMod 2)[X] // P ∈ T.filter (fun P => P.natDegree = k)} → Part7.MonicDeg k :=
              fun ⟨P, hP⟩ => ⟨P, (Part23a3.mem_monicIrredLe_iff.mp
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1).1, (Finset.mem_filter.mp hP).2⟩
            have h1 := Fintype.card_le_of_injective emb
              (fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (fun x : Part7.MonicDeg k => x.1) h))
            rwa [Fintype.card_coe, Part7.card_monic_deg_zmod2] at h1
          calc _ ≤ ∑ _P ∈ T.filter (fun P => P.natDegree = k), (L : ℝ) / (2 : ℝ) ^ (2 * k) :=
                Finset.sum_le_sum fun P hP => by
                  rw [(Finset.mem_filter.mp hP).2]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast nuH_le_L h P) (by positivity)
            _ = ((T.filter (fun P => P.natDegree = k)).card : ℝ) * ((L : ℝ) / (2 : ℝ) ^ (2 * k)) := by
                simp [Finset.sum_const]
            _ ≤ (2 : ℝ) ^ k * ((L : ℝ) / (2 : ℝ) ^ (2 * k)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = (L : ℝ) * (1 / 2 : ℝ) ^ k := by rw [two_mul, pow_add, one_div, inv_pow]; field_simp
        calc (∑ k ∈ Finset.Icc (N₀ + 1) N, _)
            ≤ (L : ℝ) * ∑ k ∈ Finset.Icc (N₀ + 1) N, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hlayer
          _ ≤ (L : ℝ) * (1 / 2 : ℝ) ^ N₀ := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hgeom : (∑ k ∈ Finset.Icc (N₀ + 1) N, (1 / 2 : ℝ) ^ k) =
                  (1 / 2 : ℝ) ^ (N₀ + 1) * ∑ t ∈ Finset.range (N - N₀), (1 / 2 : ℝ) ^ t := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun k _ => k - (N₀ + 1))
                  (fun k hk => Finset.mem_range.mpr (by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega))
                  (fun a ha b hb hab => by have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
                  (fun t ht => ⟨t + (N₀ + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
                  (fun k hk => by rw [← pow_add, show N₀ + 1 + (k - (N₀ + 1)) = k by have := (Finset.mem_Icc.mp hk).1; omega])
              rw [hgeom, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hle2 : ((1 / 2 : ℝ) ^ (N - N₀) - 1) / (1 / 2 - 1) ≤ 2 := by
                have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N - N₀) := by positivity
                rw [show ((1 / 2 : ℝ) ^ (N - N₀) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (N - N₀)) by ring]
                linarith
              calc _ ≤ (1 / 2 : ℝ) ^ (N₀ + 1) * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
                _ = (1 / 2 : ℝ) ^ N₀ := by rw [pow_succ]; ring
          _ ≤ 1 / 2 := by
              have hdiv : (L : ℝ) * (1 / 2 : ℝ) ^ N₀ = (L : ℝ) / (2 : ℝ) ^ N₀ := by
                rw [one_div, inv_pow, div_eq_mul_inv]
              rw [hdiv, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              have h2N0R : 2 * (L : ℝ) ≤ (2 : ℝ) ^ N₀ := by exact_mod_cast h2N0
              linarith
      linarith
    linarith [mul_le_mul_of_nonneg_left htail_ge hE0_pos.le]
  have hlim_ge : eulerProdPartial h N₀ / 2 ≤ c2SingularSeries h :=
    ge_of_tendsto (c2SingularSeries_eq_euler_limit hL h) (Filter.eventually_atTop.mpr ⟨N₀, hlow⟩)
  linarith

/-! ## 2. Exact admissible count on `F_{m, d}(𝔽₂)` and Corollary 1.4(i) -/

/-- Exact CRT residue count modulo a monic squarefree `rad`:
`#{R ∈ degreeLT deg rad : ∀ P ∈ irredSupp rad, ∀ j, mk P R ≠ mk P (h j)} = ∏ (2^{deg P} - ν_h(P))`. -/
private lemma admissible_rad_crt_card {L : ℕ} (h : Fin L → (ZMod 2)[X]) {rad : (ZMod 2)[X]}
    (hrad_m : rad.Monic) (hrad_sq : Squarefree rad) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) rad.natDegree)).filter
      (fun R => ∀ P ∈ Part17a.irredSupp rad, ∀ j : Fin L, AdjoinRoot.mk P R.1 ≠ AdjoinRoot.mk P (h j))).card =
      ∏ P : Part17a.irredSupp rad, (2 ^ P.1.natDegree - nuH h P.1) := by
  classical
  let _ : ∀ P : Part17a.irredSupp rad, Fintype (AdjoinRoot P.1) := fun P =>
    Part23a2.fintypeAdjoinRoot (Part23a2.prime_mem_irredSupp_props P.2).2.2.1
      (Part23a2.prime_mem_irredSupp_props P.2).2.2.2
  let eCRT := Part23a2.crtEquivSquarefree rad hrad_m hrad_sq
  let goodP : ∀ P : Part17a.irredSupp rad, Finset (AdjoinRoot P.1) := fun P =>
    Finset.univ.filter (fun r : AdjoinRoot P.1 => ∀ j : Fin L, r ≠ AdjoinRoot.mk P.1 (h j))
  have hgoodP_card : ∀ P : Part17a.irredSupp rad, (goodP P).card = 2 ^ P.1.natDegree - nuH h P.1 := by
    intro P
    have hPm := (Part23a2.prime_mem_irredSupp_props P.2).2.2.1
    have hPd := (Part23a2.prime_mem_irredSupp_props P.2).2.2.2
    have hcomp : goodP P = Finset.univ \ Finset.univ.image (fun j : Fin L => AdjoinRoot.mk P.1 (h j)) := by
      ext r; simp [goodP, eq_comm]
    have himg : (Finset.univ.image (fun j : Fin L => AdjoinRoot.mk P.1 (h j))).card = nuH h P.1 := by
      unfold nuH
      have heq : Finset.univ.image (fun j : Fin L => h j %ₘ P.1) =
          (Finset.univ.image (fun j : Fin L => AdjoinRoot.mk P.1 (h j))).image
            (fun z => AdjoinRoot.modByMonicHom hPm z) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ => ⟨AdjoinRoot.mk P.1 (h j), ⟨j, rfl⟩, hj ▸ AdjoinRoot.modByMonicHom_mk hPm (h j)⟩,
          fun ⟨_, ⟨j, rfl⟩, hx⟩ => ⟨j, hx ▸ (AdjoinRoot.modByMonicHom_mk hPm (h j)).symm⟩⟩
      rw [heq]; symm
      exact Finset.card_image_of_injective _ (fun z1 z2 hEq =>
        (Part23a2.adjoinRootEquivDegreeLT hPm hPd).injective (Subtype.ext hEq))
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Part23a2.card_adjoinRoot hPm hPd, himg]
  rw [← Finset.prod_congr rfl (fun P _ => hgoodP_card P), ← Fintype.card_piFinset goodP]
  refine Finset.card_bij (fun R _ => eCRT R)
    (fun R hR => Fintype.mem_piFinset.mpr fun P =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2 P.1 P.2⟩)
    (fun _ _ _ _ hEq => eCRT.injective hEq)
    (fun x hx => ⟨eCRT.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hP j => by
      have hxP := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx ⟨P, hP⟩)).2 j
      have heq : AdjoinRoot.mk P (eCRT.symm x).1 = x ⟨P, hP⟩ := by
        change eCRT (eCRT.symm x) ⟨P, hP⟩ = x ⟨P, hP⟩; rw [eCRT.apply_symm_apply]
      rwa [heq]⟩, eCRT.apply_symm_apply x⟩)

/-- Characterization of simultaneous squarefreeness for a fixed `F₁ ∈ MonicDeg d'`:
`∀ j, Squarefree (F₀² + X F₁² + h_j²) ↔ ∀ P ∈ irredSupp F₁, ∀ j, mk P F₀ ≠ mk P (h j)`. -/
private lemma admissible_sqfree_iff_mk_ne {L : ℕ} (h : Fin L → (ZMod 2)[X]) {m d' : ℕ}
    (F₁ : Part7.MonicDeg d') (F₀ : Part7.MonicDeg m) :
    (∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2)) ↔
      (∀ P ∈ Part17a.irredSupp F₁.1, ∀ j : Fin L, AdjoinRoot.mk P F₀.1 ≠ AdjoinRoot.mk P (h j)) := by
  have hsq_iff : ∀ j : Fin L,
      Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2) ↔ IsCoprime (F₀.1 + h j) F₁.1 := by
    intro j
    have heq : F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2 = Part7.cosetPoly F₁.1 (F₀.1 + h j) 0 := by
      unfold Part7.cosetPoly
      have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
      have hadd : (F₀.1 + h j) ^ 2 = F₀.1 ^ 2 + (h j) ^ 2 := by
        calc (F₀.1 + h j) ^ 2 = F₀.1 ^ 2 + (h j) ^ 2 + 2 * (F₀.1 * h j) := by ring
          _ = F₀.1 ^ 2 + (h j) ^ 2 := by rw [h2, zero_mul, add_zero]
      rw [mul_zero, add_zero, hadd]; ring
    rw [heq]; constructor
    · intro hsf; by_contra hnc
      have hz := Part7.coset_mobius_product_eq_zero_of_not_coprime F₁.1 (F₀.1 + h j) 0 0 (Or.inl hnc)
      have h0 : Part7.cosetPoly F₁.1 (F₀.1 + h j) 0 + (0 : (ZMod 2)[X]) ^ 2 =
          Part7.cosetPoly F₁.1 (F₀.1 + h j) 0 := by simp
      rw [h0] at hz; have hmu0 := mul_self_eq_zero.mp hz
      rw [Part7.mu_eq_pow_factors _ hsf] at hmu0; exact pow_ne_zero _ (by decide) hmu0
    · intro hc; exact (Part7.coset_mobius_product_pm_one F₁.1 (F₀.1 + h j) 0 0 hc (by simpa using hc)).1
  simp_rw [hsq_iff]; constructor
  · intro hc P hP j hEq
    have hPp := (Part23a2.prime_mem_irredSupp_props hP).1
    have hPdvdF := (Part17a.dvd_iff_mult_pos hPp F₁.2.1.ne_zero).mpr (Part17a.mult_pos_of_mem_irredSupp hP)
    have hPdvdA : P ∣ F₀.1 - h j := AdjoinRoot.mk_eq_mk.mp hEq
    have hadd : F₀.1 - h j = F₀.1 + h j := by
      have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
      calc F₀.1 - h j = F₀.1 + h j - 2 * h j := by ring
        _ = F₀.1 + h j := by rw [h2, zero_mul, sub_zero]
    rw [hadd] at hPdvdA; exact hPp.not_isUnit ((hc j).isRelPrime hPdvdA hPdvdF)
  · intro hne j
    have hrel : IsRelPrime F₁.1 (F₀.1 + h j) := by
      rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors F₁.2.1.ne_zero]
      intro P hPF hPA hPp
      have hPmem : P ∈ Part17a.irredSupp F₁.1 :=
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Part17a.dvd_iff_mult_pos hPp F₁.2.1.ne_zero).mp hPF))
      apply hne P hPmem j; apply AdjoinRoot.mk_eq_mk.mpr
      have hadd : F₀.1 - h j = F₀.1 + h j := by
        have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
        calc F₀.1 - h j = F₀.1 + h j - 2 * h j := by ring
          _ = F₀.1 + h j := by rw [h2, zero_mul, sub_zero]
      rwa [hadd]
    exact hrel.symm.isCoprime

open Classical in
/-- Exact admissible count for a fixed nonzero `F₁ ∈ MonicDeg d'` (`d' < m`). -/
private lemma admissible_count_fixed_F1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) {m d' : ℕ} (hd' : d' < m)
    (F₁ : Part7.MonicDeg d') :
    (((Finset.univ : Finset (Part7.MonicDeg m)).filter
      (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2))).card : ℝ) =
    (2 : ℝ) ^ m * ∏ P ∈ Part17a.irredSupp F₁.1, (1 - (nuH h P : ℝ) / (2 : ℝ) ^ P.natDegree) := by
  classical
  set rad := ∏ P ∈ Part17a.irredSupp F₁.1, P
  have hrad_props := prod_irred_props (T := Part17a.irredSupp F₁.1) fun P hP =>
    let ⟨_, hIrr, hPm, _⟩ := Part23a2.prime_mem_irredSupp_props hP; ⟨hPm, hIrr⟩
  have hrad_m : rad.Monic := hrad_props.1
  have hrad_sq : Squarefree rad := hrad_props.2.1
  have hrad_deg_sum : rad.natDegree = ∑ P ∈ Part17a.irredSupp F₁.1, P.natDegree := hrad_props.2.2.1
  have hrad_supp : Part17a.irredSupp rad = Part17a.irredSupp F₁.1 := hrad_props.2.2.2.1
  have hrad_dvd : rad ∣ F₁.1 := by
    rw [Part17a.eq_prod_irredSupp F₁.2.1.ne_zero]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP =>
      dvd_pow_self P (Nat.one_le_iff_ne_zero.mp (Part17a.mult_pos_of_mem_irredSupp hP))
  have hrad_deg_lt : rad.natDegree < m := by
    have hle := Polynomial.natDegree_le_of_dvd hrad_dvd F₁.2.1.ne_zero; rw [F₁.2.2] at hle; omega
  have hcos_mon : ∀ (R : Polynomial.degreeLT (ZMod 2) rad.natDegree)
      (Q : Polynomial.degreeLT (ZMod 2) (m - rad.natDegree)),
      (R.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + Q.1)).Monic ∧
      (R.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + Q.1)).natDegree = m := by
    intro R Q
    have hXp : (Polynomial.X : (ZMod 2)[X]) ^ (m - rad.natDegree) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hRXdeg : (rad * Polynomial.X ^ (m - rad.natDegree)).natDegree = m := by
      rw [Polynomial.natDegree_mul hrad_m.ne_zero hXp, Polynomial.natDegree_X_pow]; omega
    have hsmall : (rad * Q.1 + R.1).degree < (rad * Polynomial.X ^ (m - rad.natDegree)).degree := by
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hrad_m.ne_zero hXp), hRXdeg]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rcases eq_or_ne Q.1 0 with hQ0 | hQ0
        · rw [hQ0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
        · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hrad_m.ne_zero,
            Polynomial.degree_eq_natDegree hQ0, ← Nat.cast_add]
          have hQlt := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) Q.2
          exact_mod_cast (by omega : rad.natDegree + Q.1.natDegree < m)
      · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp R.2) (by exact_mod_cast le_of_lt hrad_deg_lt)
    have heq : R.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + Q.1) =
        rad * Polynomial.X ^ (m - rad.natDegree) + (rad * Q.1 + R.1) := by ring
    rw [heq]
    exact ⟨(hrad_m.mul (Polynomial.monic_X_pow _)).add_of_left hsmall,
      by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsmall, hRXdeg]⟩
  let φ : Polynomial.degreeLT (ZMod 2) rad.natDegree × Polynomial.degreeLT (ZMod 2) (m - rad.natDegree) →
      Part7.MonicDeg m := fun p => ⟨p.1.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + p.2.1), hcos_mon p.1 p.2⟩
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨?_, ?_⟩
    · rintro ⟨R₁, Q₁⟩ ⟨R₂, Q₂⟩ hEq
      have hv : R₁.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + Q₁.1) =
          R₂.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + Q₂.1) := congrArg Subtype.val hEq
      have hsub : R₁.1 - R₂.1 = rad * (Q₂.1 - Q₁.1) := by linear_combination hv
      have hQeq : Q₁ = Q₂ := by
        apply Subtype.ext; by_contra hne
        have hsubQ : Q₂.1 - Q₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        rcases Nat.eq_zero_or_pos rad.natDegree with h0 | hpos
        · have hR1 : R₁.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₁.2
          have hR2 : R₂.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₂.2
          rw [Part23b1.eq_zero_of_mem_degreeLT_zero hR1, Part23b1.eq_zero_of_mem_degreeLT_zero hR2, sub_self] at hsub
          exact hsubQ ((mul_eq_zero.mp hsub.symm).resolve_left hrad_m.ne_zero)
        · have hdegL : (R₁.1 - R₂.1).natDegree < rad.natDegree :=
            lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
              (max_lt (Part23b1.natDegree_lt_of_mem_degreeLT hpos R₁.2) (Part23b1.natDegree_lt_of_mem_degreeLT hpos R₂.2))
          rw [hsub, Polynomial.natDegree_mul hrad_m.ne_zero hsubQ] at hdegL; omega
      subst hQeq; exact Prod.ext (Subtype.ext (by linear_combination hv)) rfl
    · rw [Fintype.card_prod, Part23b1.card_degreeLT_zmod2, Part23b1.card_degreeLT_zmod2, Part7.card_monic_deg_zmod2,
        ← pow_add, show rad.natDegree + (m - rad.natDegree) = m by omega]
  have hcount_nat :
      ((Finset.univ : Finset (Part7.MonicDeg m)).filter
        (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2))).card =
      2 ^ (m - rad.natDegree) * ∏ P : Part17a.irredSupp rad, (2 ^ P.1.natDegree - nuH h P.1) := by
    have hcard_eq :
        ((Finset.univ : Finset (Part7.MonicDeg m)).filter
          (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2))).card =
        ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) rad.natDegree)).filter
          (fun R => ∀ P ∈ Part17a.irredSupp rad, ∀ j : Fin L, AdjoinRoot.mk P R.1 ≠ AdjoinRoot.mk P (h j))).card *
          2 ^ (m - rad.natDegree) := by
      have h1 :
          ((Finset.univ : Finset (Part7.MonicDeg m)).filter
            (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2))).card =
          ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) rad.natDegree ×
              Polynomial.degreeLT (ZMod 2) (m - rad.natDegree))).filter
            (fun p => ∀ P ∈ Part17a.irredSupp rad, ∀ j : Fin L, AdjoinRoot.mk P p.1.1 ≠ AdjoinRoot.mk P (h j))).card := by
        refine Finset.card_bij (fun F₀ _ => (Equiv.ofBijective φ hbij).symm F₀)
          (fun F₀ hF₀ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hP j => by
            have hcond := (admissible_sqfree_iff_mk_ne h F₁ F₀).mp (Finset.mem_filter.mp hF₀).2
            set p := (Equiv.ofBijective φ hbij).symm F₀
            have hmk : AdjoinRoot.mk P F₀.1 = AdjoinRoot.mk P p.1.1 := by
              rw [← (Equiv.ofBijective φ hbij).apply_symm_apply F₀]; apply AdjoinRoot.mk_eq_mk.mpr
              change P ∣ (p.1.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + p.2.1)) - p.1.1
              rw [show (p.1.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + p.2.1)) - p.1.1 =
                rad * (Polynomial.X ^ (m - rad.natDegree) + p.2.1) by ring]
              exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id (hrad_supp ▸ hP)) _
            rw [← hmk]; exact hcond P (hrad_supp ▸ hP) j⟩)
          (fun _ _ _ _ hEq => (Equiv.ofBijective φ hbij).symm.injective hEq)
          (fun p hp => ⟨φ p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (admissible_sqfree_iff_mk_ne h F₁ (φ p)).mpr fun P hP i => by
              have hmk : AdjoinRoot.mk P (φ p).1 = AdjoinRoot.mk P p.1.1 := by
                apply AdjoinRoot.mk_eq_mk.mpr
                change P ∣ (p.1.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + p.2.1)) - p.1.1
                rw [show (p.1.1 + rad * (Polynomial.X ^ (m - rad.natDegree) + p.2.1)) - p.1.1 =
                  rad * (Polynomial.X ^ (m - rad.natDegree) + p.2.1) by ring]
                exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hP) _
              rw [hmk]; exact (Finset.mem_filter.mp hp).2 P (hrad_supp.symm ▸ hP) i⟩,
            (Equiv.ofBijective φ hbij).symm_apply_apply p⟩)
      rw [h1]
      have hprod_filt :
          (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) rad.natDegree ×
              Polynomial.degreeLT (ZMod 2) (m - rad.natDegree))).filter
            (fun p => ∀ P ∈ Part17a.irredSupp rad, ∀ j : Fin L, AdjoinRoot.mk P p.1.1 ≠ AdjoinRoot.mk P (h j)) =
          ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) rad.natDegree)).filter
            (fun R => ∀ P ∈ Part17a.irredSupp rad, ∀ j : Fin L, AdjoinRoot.mk P R.1 ≠ AdjoinRoot.mk P (h j))) ×ˢ
            Finset.univ := by ext p; simp
      rw [hprod_filt, Finset.card_product, Finset.card_univ, Part23b1.card_degreeLT_zmod2]
    rw [hcard_eq, admissible_rad_crt_card h hrad_m hrad_sq, mul_comm]
  rw [hcount_nat]
  have hcast : ((2 ^ (m - rad.natDegree) * ∏ P : Part17a.irredSupp rad, (2 ^ P.1.natDegree - nuH h P.1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (m - rad.natDegree) * ∏ P ∈ Part17a.irredSupp F₁.1, ((2 : ℝ) ^ P.natDegree - (nuH h P : ℝ)) := by
    push_cast; congr 1
    rw [← Finset.prod_coe_sort (Part17a.irredSupp F₁.1)]
    refine Finset.prod_bij (fun P _ => (⟨P.1, hrad_supp ▸ P.2⟩ : Part17a.irredSupp F₁.1))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (show a.1 = b.1 from congrArg (fun x : Part17a.irredSupp F₁.1 => x.1) h))
      (fun P _ => ⟨⟨P.1, hrad_supp.symm ▸ P.2⟩, Finset.mem_univ _, rfl⟩)
      (fun P _ => by
        rw [Nat.cast_sub (nuH_le_two_pow_deg h (Part23a2.prime_mem_irredSupp_props P.2).2.2.1
          (Part23a2.prime_mem_irredSupp_props P.2).2.2.2)]; push_cast; rfl)
  rw [hcast]
  have hfactor : (∏ P ∈ Part17a.irredSupp F₁.1, ((2 : ℝ) ^ P.natDegree - (nuH h P : ℝ))) =
      (2 : ℝ) ^ rad.natDegree * ∏ P ∈ Part17a.irredSupp F₁.1, (1 - (nuH h P : ℝ) / (2 : ℝ) ^ P.natDegree) := by
    rw [hrad_deg_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => by
      have hne : (2 : ℝ) ^ P.natDegree ≠ 0 := by positivity
      field_simp
  rw [hfactor, ← mul_assoc, ← pow_add, show m - rad.natDegree + rad.natDegree = m by omega]

open Classical in
/-- Exact degree-`d'` layer sum of admissible polynomials:
`∑_{F₁ ∈ MonicDeg d'} #{F₀ : adm} = 2^{m + d'} · ∑_{k=0}^{d'} b_k(h)`. -/
private lemma admissible_layer_sum_exact {L : ℕ} (h : Fin L → (ZMod 2)[X]) {m d' : ℕ} (hd'_lt : d' < m) :
    (∑ F₁ : Part7.MonicDeg d',
      (((Finset.univ : Finset (Part7.MonicDeg m)).filter
        (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2))).card : ℝ)) =
    (2 : ℝ) ^ (m + d') * ∑ k ∈ Finset.range (d' + 1), singularTerm h k := by
  classical
  simp_rw [admissible_count_fixed_F1 h hd'_lt]
  rw [← Finset.mul_sum, pow_add, mul_assoc]; congr 1
  have hexpF1 : ∀ F₁ : Part7.MonicDeg d',
      (∏ P ∈ Part17a.irredSupp F₁.1, (1 - (nuH h P : ℝ) / (2 : ℝ) ^ P.natDegree)) =
      ∑ k ∈ Finset.range (d' + 1), ∑ D : Part7.MonicDeg k,
        if D.1 ∣ F₁.1 then
          (Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)) / (2 : ℝ) ^ k
        else 0 := by
    intro F₁
    have h1 : (∏ P ∈ Part17a.irredSupp F₁.1, (1 - (nuH h P : ℝ) / (2 : ℝ) ^ P.natDegree)) =
        ∑ T ∈ (Part17a.irredSupp F₁.1).powerset,
          ((-1 : ℝ) ^ T.card * (∏ P ∈ T, (nuH h P : ℝ)) / (2 : ℝ) ^ (∑ P ∈ T, P.natDegree)) := by
      have hrew : (∏ P ∈ Part17a.irredSupp F₁.1, (1 - (nuH h P : ℝ) / (2 : ℝ) ^ P.natDegree)) =
          ∏ P ∈ Part17a.irredSupp F₁.1, ((-(nuH h P : ℝ) / (2 : ℝ) ^ P.natDegree) + 1) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hrew, Finset.prod_add]; refine Finset.sum_congr rfl fun T _ => ?_
      simp only [Finset.prod_const_one, mul_one]
      have h2 : (∏ P ∈ T, (-(nuH h P : ℝ) / (2 : ℝ) ^ P.natDegree)) =
          (∏ P ∈ T, ((-1 : ℝ) * (nuH h P : ℝ))) / ∏ P ∈ T, (2 : ℝ) ^ P.natDegree := by
        rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
      rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hTF_irred : ∀ T ∈ (Part17a.irredSupp F₁.1).powerset, ∀ P ∈ T, P.Monic ∧ Irreducible P :=
      fun T hT P hP => let ⟨_, hIrr, hPm, _⟩ := Part23a2.prime_mem_irredSupp_props ((Finset.mem_powerset.mp hT) hP); ⟨hPm, hIrr⟩
    have hTdvdF : ∀ T ∈ (Part17a.irredSupp F₁.1).powerset, (∏ P ∈ T, P) ∣ F₁.1 := fun T hT => by
      have hTF := Finset.mem_powerset.mp hT
      rw [Part17a.eq_prod_irredSupp F₁.2.1.ne_zero]
      exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun P hP =>
        dvd_pow_self P (Nat.one_le_iff_ne_zero.mp (Part17a.mult_pos_of_mem_irredSupp (hTF hP))))
        (Finset.prod_dvd_prod_of_subset T (Part17a.irredSupp F₁.1) _ hTF)
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d' + 1)) (g := fun T => ∑ P ∈ T, P.natDegree)
      (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have hle := Polynomial.natDegree_le_of_dvd (hTdvdF T hT) F₁.2.1.ne_zero
        rw [F₁.2.2, (prod_irred_props (hTF_irred T hT)).2.2.1] at hle; exact hle)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrhs_sq : (∑ D : Part7.MonicDeg k,
        if D.1 ∣ F₁.1 then (Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)) / (2 : ℝ) ^ k else 0) =
        ∑ D ∈ (Finset.univ : Finset (Part7.MonicDeg k)).filter (fun D => D.1 ∣ F₁.1 ∧ Squarefree D.1),
          (Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ)) / (2 : ℝ) ^ k := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun D _ => ?_
      by_cases hd : D.1 ∣ F₁.1
      · by_cases hsq : Squarefree D.1
        · simp [hd, hsq]
        · rw [ite_eq_left hd, ite_eq_right (fun hc => hsq hc.2), Part7.mu_of_not_squarefree _ hsq]; simp
      · simp [hd]
    rw [hrhs_sq]
    refine Finset.sum_bij (fun T hT =>
        (⟨∏ P ∈ T, P,
          (prod_irred_props (hTF_irred T (Finset.mem_filter.mp hT).1)).1,
          (prod_irred_props (hTF_irred T (Finset.mem_filter.mp hT).1)).2.2.1.trans
            (Finset.mem_filter.mp hT).2⟩ : Part7.MonicDeg k))
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTdvdF T (Finset.mem_filter.mp hT).1,
        (prod_irred_props (hTF_irred T (Finset.mem_filter.mp hT).1)).2.1⟩)
      (fun T1 h1 T2 h2 hEq => by
        have hp1 := prod_irred_props (hTF_irred T1 (Finset.mem_filter.mp h1).1)
        have hp2 := prod_irred_props (hTF_irred T2 (Finset.mem_filter.mp h2).1)
        have hval : (∏ P ∈ T1, P) = ∏ P ∈ T2, P := congrArg Subtype.val hEq
        rw [← hp1.2.2.2.1, ← hp2.2.2.2.1, hval])
      (fun D hD => by
        have ⟨hDdvd, hDsq⟩ := (Finset.mem_filter.mp hD).2
        have hsub : Part17a.irredSupp D.1 ⊆ Part17a.irredSupp F₁.1 := fun P hP => by
          have hPp := (Part23a2.prime_mem_irredSupp_props hP).1
          have hPF := dvd_trans ((Part17a.dvd_iff_mult_pos hPp D.2.1.ne_zero).mpr (Part17a.mult_pos_of_mem_irredSupp hP)) hDdvd
          exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Part17a.dvd_iff_mult_pos hPp F₁.2.1.ne_zero).mp hPF))
        have hprod := (Part23a2.sqfree_eq_prod_irredSupp D.2.1.ne_zero hDsq).symm
        have hdeg : ∑ P ∈ Part17a.irredSupp D.1, P.natDegree = k := by
          have := congrArg Polynomial.natDegree hprod
          rw [D.2.2, Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (Part23a2.prime_mem_irredSupp_props hP).2.2.1)] at this
          exact this
        exact ⟨Part17a.irredSupp D.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdeg⟩, Subtype.ext hprod⟩)
      (fun T hT => by
        have hp := prod_irred_props (hTF_irred T (Finset.mem_filter.mp hT).1)
        dsimp only
        rw [hp.2.2.2.1, hp.2.2.2.2, (Finset.mem_filter.mp hT).2])
  simp_rw [hexpF1]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_comm]; unfold singularTerm; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_mul : ((Finset.univ : Finset (Part7.MonicDeg d')).filter (fun F₁ => D.1 ∣ F₁.1)).card = 2 ^ (d' - k) := by
    let emb : Part7.MonicDeg (d' - k) → Part7.MonicDeg d' := fun Q =>
      ⟨D.1 * Q.1, D.2.1.mul Q.2.1, by rw [Polynomial.natDegree_mul D.2.1.ne_zero Q.2.1.ne_zero, D.2.2, Q.2.2]; omega⟩
    have hEq : (Finset.univ : Finset (Part7.MonicDeg d')).filter (fun F₁ => D.1 ∣ F₁.1) = Finset.univ.image emb := by
      ext F₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨Q, hQ⟩ => by
        have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact F₁.2.1.ne_zero hQ
        refine ⟨⟨Q, Part17a.monic_of_ne_zero hQne, ?_⟩, Subtype.ext hQ.symm⟩
        have := congrArg Polynomial.natDegree hQ
        rw [F₁.2.2, Polynomial.natDegree_mul D.2.1.ne_zero hQne, D.2.2] at this; omega,
        fun ⟨Q, hQ⟩ => ⟨Q.1, (congrArg Subtype.val hQ).symm⟩⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h =>
      Subtype.ext (mul_left_cancel₀ D.2.1.ne_zero (congrArg Subtype.val h))),
      Finset.card_univ, Part7.card_monic_deg_zmod2]
  rw [hcard_mul]; push_cast
  have hpow : (2 : ℝ) ^ (d' - k) / (2 : ℝ) ^ k = (2 : ℝ) ^ d' / (2 : ℝ) ^ (2 * k) := by
    have h1 : (2 : ℝ) ^ d' = (2 : ℝ) ^ (d' - k) * (2 : ℝ) ^ k := by rw [← pow_add, show d' - k + k = d' by omega]
    rw [h1, two_mul, pow_add]; field_simp
  calc _ = ((2 : ℝ) ^ (d' - k) / (2 : ℝ) ^ k) * ((Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ))) := by ring
    _ = ((2 : ℝ) ^ d' / (2 : ℝ) ^ (2 * k)) * ((Part7.muZMod2 D.1 : ℝ) * (∏ P ∈ Part17a.irredSupp D.1, (nuH h P : ℝ))) := by rw [hpow]
    _ = _ := by ring

/-- **Corollary 1.4(i)**: For any `L ≥ 1` and `h : Fin L → (ZMod 2)[X]`,
`|F_{m, d}^{adm}(h)| / |F_{m, d}| = c_2(h) + O_L((d + 1)^L · 2^{-d})`. -/
theorem corollary_1_4_i_admissible_density {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m d : ℕ), d < m →
      |((FamilyFmdAdm m d h).card : ℝ) / (Fintype.card (Part7.FamilyFmd m d) : ℝ) -
        c2SingularSeries h| ≤ C * ((d + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ d := by
  classical
  set C_tail : ℝ := Real.exp ((L : ℝ) - 1) * (2 : ℝ) ^ (L - 1) *
    (∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ t)
  have hCt_nn : 0 ≤ C_tail := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨C_tail + c2SingularSeries h + 1, by linarith [c2SingularSeries_pos hL h], ?_⟩
  intro m d hd
  have hcardF : (Fintype.card (Part7.FamilyFmd m d) : ℝ) = (2 : ℝ) ^ (m + d + 1) := by
    rw [Part7.family_Fmd_card_exact m d hd]; push_cast; rfl
  rw [hcardF]
  have hAdm_split :
      ((FamilyFmdAdm m d h).card : ℝ) =
      (((Finset.univ : Finset (Part7.MonicDeg m)).filter
          (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2))).card : ℝ) +
      ∑ d' ∈ Finset.range (d + 1),
        ∑ F₁ : Part7.MonicDeg d',
          (((Finset.univ : Finset (Part7.MonicDeg m)).filter
            (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2))).card : ℝ) := by
    have h1 : (FamilyFmdAdm m d h).card =
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
          ((Finset.univ : Finset (Part7.MonicDeg m)).filter
            (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2))).card := by
      unfold FamilyFmdAdm
      have heq := Fintype.card_congr ((Part7.fmdEquiv m d).subtypeEquiv (p := fun p =>
        ∀ j : Fin L, Squarefree ((Part7.fmdEquiv m d p).1 + (h j) ^ 2))
        (q := fun F => ∀ j : Fin L, Squarefree (F.1 + (h j) ^ 2)) (fun _ => Iff.rfl))
      rw [Fintype.card_subtype, Fintype.card_subtype] at heq
      rw [← heq]; simp_rw [Finset.card_filter]; rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Polynomial.degreeLT (ZMod 2) (d + 1)))]
    push_cast; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1))
      (g := fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) => F₁.1.natDegree)
      (fun F₁ _ => Finset.mem_range.mpr (Part23b1.natDegree_lt_of_mem_degreeLT (by omega) F₁.2))]
    refine Finset.sum_congr rfl fun d' hd' => ?_
    have hd'le : d' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
    refine Finset.sum_bij (fun F₁ hF₁ =>
        (⟨F₁.1, Part17a.monic_of_ne_zero (fun h0 => (Finset.mem_erase.mp (Finset.mem_filter.mp hF₁).1).1 (Subtype.ext h0)),
          (Finset.mem_filter.mp hF₁).2⟩ : Part7.MonicDeg d'))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hEq => Subtype.ext (show a.1 = b.1 from congrArg (fun x : Part7.MonicDeg d' => x.1) hEq))
      (fun G _ => ⟨⟨G.1, Part23b1.mem_degreeLT_of_natDegree_lt (by rw [G.2.2]; omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => G.2.1.ne_zero (congrArg Subtype.val h0),
          Finset.mem_univ _⟩, G.2.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hAdm_split, Finset.sum_congr rfl (fun d' hd' => admissible_layer_sum_exact h (by have := Finset.mem_range.mp hd'; omega)), add_div]
  set z0 : ℝ := (((Finset.univ : Finset (Part7.MonicDeg m)).filter
    (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2))).card : ℝ)
  have hz0_le : |z0 / (2 : ℝ) ^ (m + d + 1)| ≤ (1 / 2 : ℝ) ^ d := by
    rw [abs_of_nonneg (by positivity)]
    have hz0 : z0 ≤ (2 : ℝ) ^ m := by
      have h1 := Finset.card_le_univ ((Finset.univ : Finset (Part7.MonicDeg m)).filter
        (fun F₀ => ∀ j : Fin L, Squarefree (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2)))
      rw [Part7.card_monic_deg_zmod2] at h1
      dsimp only [z0]; exact_mod_cast h1
    calc z0 / (2 : ℝ) ^ (m + d + 1) ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ (m + d + 1) := div_le_div_of_nonneg_right hz0 (by positivity)
      _ = (1 / 2 : ℝ) ^ (d + 1) := by rw [show m + d + 1 = m + (d + 1) by omega, pow_add, one_div, inv_pow]; field_simp
      _ ≤ (1 / 2 : ℝ) ^ d := by
          rw [pow_succ]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
          linarith
  have hgeom_sum : (∑ d' ∈ Finset.range (d + 1), (2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)) = 1 - (1 / 2 : ℝ) ^ (d + 1) := by
    have hterm : ∀ d' ∈ Finset.range (d + 1), (2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1) = (2 : ℝ) ^ d' / (2 : ℝ) ^ (d + 1) :=
      fun _ _ => by rw [show m + d + 1 = m + (d + 1) by omega, pow_add, pow_add]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), one_div, inv_pow]; field_simp; ring
  have hmain_diff :
      |(∑ d' ∈ Finset.range (d + 1), (2 : ℝ) ^ (m + d') * ∑ k ∈ Finset.range (d' + 1), singularTerm h k) /
          (2 : ℝ) ^ (m + d + 1) - c2SingularSeries h| ≤
      (C_tail + c2SingularSeries h) * ((d + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ d := by
    have hrew : (∑ d' ∈ Finset.range (d + 1), (2 : ℝ) ^ (m + d') * ∑ k ∈ Finset.range (d' + 1), singularTerm h k) /
          (2 : ℝ) ^ (m + d + 1) - c2SingularSeries h =
        (∑ d' ∈ Finset.range (d + 1), ((2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)) *
          ((∑ k ∈ Finset.range (d' + 1), singularTerm h k) - c2SingularSeries h)) -
        (1 / 2 : ℝ) ^ (d + 1) * c2SingularSeries h := by
      have hterm1 : (∑ d' ∈ Finset.range (d + 1), (2 : ℝ) ^ (m + d') * ∑ k ∈ Finset.range (d' + 1), singularTerm h k) /
            (2 : ℝ) ^ (m + d + 1) =
          ∑ d' ∈ Finset.range (d + 1), ((2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)) *
            ∑ k ∈ Finset.range (d' + 1), singularTerm h k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hterm1]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hgeom_sum]; ring
    rw [hrew]
    have hsum_err : |∑ d' ∈ Finset.range (d + 1), ((2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)) *
          ((∑ k ∈ Finset.range (d' + 1), singularTerm h k) - c2SingularSeries h)| ≤
        C_tail * ((d + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ d' ∈ Finset.range (d + 1), ((2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)) *
              (C_tail * ((d' + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ d') :=
            Finset.sum_le_sum fun d' _ => by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)), abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (singularSeries_tail_bound hL h d') (by positivity)
        _ ≤ ∑ _d' ∈ Finset.range (d + 1), (C_tail * ((d + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ d) :=
            Finset.sum_le_sum fun d' hd' => by
              have hpow : ((2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)) * (1 / 2 : ℝ) ^ d' ≤ (1 / 2 : ℝ) ^ d := by
                rw [pow_add, pow_add, pow_add, pow_one, one_div, inv_pow, inv_pow]
                have hfrac : (2 : ℝ) ^ m * (2 : ℝ) ^ d' / ((2 : ℝ) ^ m * (2 : ℝ) ^ d * 2) * ((2 : ℝ) ^ d')⁻¹ =
                    (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ := by field_simp
                rw [hfrac]
                have hnn : 0 ≤ ((2 : ℝ) ^ d)⁻¹ := by positivity
                linarith
              have hd'1 : ((d' + 1 : ℕ) : ℝ) ^ (L - 1) ≤ ((d + 1 : ℕ) : ℝ) ^ (L - 1) :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd'))) _
              calc _ = C_tail * ((d' + 1 : ℕ) : ℝ) ^ (L - 1) * (((2 : ℝ) ^ (m + d') / (2 : ℝ) ^ (m + d + 1)) * (1 / 2 : ℝ) ^ d') := by ring
                _ ≤ C_tail * ((d + 1 : ℕ) : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ d := by gcongr
        _ = C_tail * ((d + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ d := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hLpow : ((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (L - 1) = ((d + 1 : ℕ) : ℝ) ^ L := by
              rw [← pow_succ', show L - 1 + 1 = L by omega]
            calc _ = C_tail * (((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (L - 1)) * (1 / 2 : ℝ) ^ d := by ring
              _ = _ := by rw [hLpow]
    have hc2_err : |(1 / 2 : ℝ) ^ (d + 1) * c2SingularSeries h| ≤
        c2SingularSeries h * ((d + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ d := by
      rw [abs_of_pos (mul_pos (by positivity) (c2SingularSeries_pos hL h)), pow_succ]
      have hd1L : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)
      have hnn : 0 ≤ c2SingularSeries h * (1 / 2 : ℝ) ^ d := mul_nonneg (c2SingularSeries_pos hL h).le (by positivity)
      nlinarith
    exact (abs_sub _ _).trans ((add_le_add hsum_err hc2_err).trans_eq (by ring))
  have htri : |z0 / (2 : ℝ) ^ (m + d + 1) +
        (∑ d' ∈ Finset.range (d + 1), (2 : ℝ) ^ (m + d') * ∑ k ∈ Finset.range (d' + 1), singularTerm h k) /
          (2 : ℝ) ^ (m + d + 1) - c2SingularSeries h| ≤
      |z0 / (2 : ℝ) ^ (m + d + 1)| +
      |(∑ d' ∈ Finset.range (d + 1), (2 : ℝ) ^ (m + d') * ∑ k ∈ Finset.range (d' + 1), singularTerm h k) /
          (2 : ℝ) ^ (m + d + 1) - c2SingularSeries h| := by rw [add_sub_assoc]; exact abs_add_le _ _
  have hd1L : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)
  have hz0' : |z0 / (2 : ℝ) ^ (m + d + 1)| ≤ 1 * ((d + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ d := by
    refine hz0_le.trans ?_
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
    nlinarith
  linarith

/-- For any `θ ∈ (1/2, 1)` and `h : Fin L → (ZMod 2)[X]` (`L ≥ 1`), eventually
`|F_{m, ⌊θ m⌋}^{adm}(h)| ≥ (c_2(h) / 2) · |F_{m, ⌊θ m⌋}| > 0`. -/
theorem eventually_admissible_density_ge_half {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀,
      (c2SingularSeries h / 2) * (Fintype.card (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊) : ℝ) ≤
        ((FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ) ∧
      0 < (FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card := by
  obtain ⟨C, hC, hdens⟩ := corollary_1_4_i_admissible_density hL h
  have hc2 : 0 < c2SingularSeries h := c2SingularSeries_pos hL h
  have hlim : Filter.Tendsto (fun d : ℕ => C * ((d + 1 : ℕ) : ℝ) ^ L * (1 / 2 : ℝ) ^ d)
      Filter.atTop (nhds 0) :=
    (((summable_poly_half_pow L).mul_left C).tendsto_atTop_zero).congr fun d => by ring
  obtain ⟨D₀, hD₀⟩ := (Metric.tendsto_atTop.mp hlim) (c2SingularSeries h / 2) (by linarith)
  refine ⟨max 1 (2 * D₀ + 2), le_max_left _ _, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 2 * D₀ + 2 ≤ m := le_trans (le_max_right _ _) hm
  set d := ⌊θ * (m : ℝ)⌋₊
  have hd_lt : d < m := by
    have h1 : (d : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
    have h2 : θ * (m : ℝ) < (m : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    exact_mod_cast (lt_of_le_of_lt h1 h2)
  have hd_ge : D₀ ≤ d := Nat.le_floor (by
    have hm2R : (2 * D₀ + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith)
  have herr := hD₀ d hd_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at herr
  have hbound := hdens m d hd_lt
  have hcard_pos : (0 : ℝ) < (Fintype.card (Part7.FamilyFmd m d) : ℝ) := by
    rw [Part7.family_Fmd_card_exact m d hd_lt]; positivity
  have hmul : (c2SingularSeries h / 2) * (Fintype.card (Part7.FamilyFmd m d) : ℝ) ≤
      ((FamilyFmdAdm m d h).card : ℝ) :=
    (le_div_iff₀ hcard_pos).mp (by have := (abs_sub_le_iff.mp hbound).2; linarith)
  exact ⟨hmul, by exact_mod_cast lt_of_lt_of_le (mul_pos (by linarith) hcard_pos) hmul⟩

end Char2Chowla.Part23c1
