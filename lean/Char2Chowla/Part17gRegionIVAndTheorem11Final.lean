/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part2DoubleFrobenius
import Char2Chowla.Part4FullSpaceL1
import Char2Chowla.Part5Char2PolyBridge
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part12DoubleFrobeniusAndCRTPlancherel
import Char2Chowla.Part14SmoothFactorAndFourRegionAssembly
import Char2Chowla.Part16EndToEndFullSpaceChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase
import Char2Chowla.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Char2Chowla.Part17eRegionIVAndTheorem11Assembly

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 17g: Region IV fibre Plancherel bound and the unconditional Theorem 1.1

This module builds on `Part17d` and `Part17e` (and does **not** import `Part17f`) against the
shared 25-module `.olean` cache, and closes the Region IV half of the Fruit 1 architecture:

* §1 the coset decomposition `cosetEquiv` of `degreeLT n` by a monic modulus `K` of degree
  `≤ n`, and the **constant-fibre CRT sum lemma** `sum_prod_unit_modByMonic_two`: for a finite
  set `S` of pairwise coprime monic polynomials of positive degree, the sum over
  `degreeLT n₁ × degreeLT n₂` of a product of local factors of `(v·e P) mod P` is
  `2 ^ (n₁ + n₂ − 2 deg ∏ S) · ∏ P ∈ S, ∑_{u,t} f P u t`;
* §2 the **partial 2D Fourier inversion** `two_pow_mul_sum_frobBox_fourier` for the residue
  character `Part17d.resChar` over an affine sub-box of `degreeLT (deg M)`, and the subgroup
  orthogonality `sum_resChar_subgroup`;
* §3 the bridge between `Part17e.localWalsh` and the local Walsh transform `W` of
  `Part17d.DoubleFrobCRTFactorizationProp` (`localWalsh_eq_walshAdjoin`);
* §4 the **Region IV fibre Plancherel bound** `region_IV_fiber_plancherel_bound` (Target 1);
* §5 the **Region III bound with the cutoff `R`** `region_III_real_bound_cutoff_R`, which
  instantiates `Part17d.region_III_real_bound` at `α = log R / y`, `y = ⌊m / R⌋` and yields the
  `Part16` `TIII` bound verbatim (Target 3, part 1);
* §6 the **Region IV real bound** `region_IV_real_bound` together with the per-stratum lemma
  `region_IV_stratum_bound` (Target 2).

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Char2Chowla.Part17g

open Polynomial Finset

/-! ## 1. Coset decomposition of `degreeLT` and the constant-fibre CRT sum lemma -/

theorem mem_degreeLT_of_natDegree_lt {p : (ZMod 2)[X]} {n : ℕ} (h : p.natDegree < n) :
    p ∈ Polynomial.degreeLT (ZMod 2) n :=
  Polynomial.mem_degreeLT.mpr
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr h))

theorem mem_degreeLT_mono {p : (ZMod 2)[X]} {n j : ℕ} (hp : p ∈ Polynomial.degreeLT (ZMod 2) n)
    (h : n ≤ j) : p ∈ Polynomial.degreeLT (ZMod 2) j :=
  Polynomial.mem_degreeLT.mpr
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hp) (WithBot.coe_le_coe.mpr h))

theorem natDegree_lt_of_mem_degreeLT {p : (ZMod 2)[X]} {n : ℕ}
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) n) (hp0 : p ≠ 0) : p.natDegree < n := by
  have hd : p.degree < (n : WithBot ℕ) := Polynomial.mem_degreeLT.mp hp
  rw [Polynomial.degree_eq_natDegree hp0] at hd
  exact WithBot.coe_lt_coe.mp hd

/-- Reduction modulo a monic `K` is the identity on `degreeLT (deg K)`. -/
theorem modByMonic_eq_self_of_mem_degreeLT {K p : (ZMod 2)[X]} (hK : K.Monic)
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) K.natDegree) : p %ₘ K = p := by
  by_cases h1 : 1 ≤ K.natDegree
  · exact Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hK
      (Char2Chowla.Part17e.natDegree_lt_of_mem_degreeLT' h1 hp)
  · have hK1 : K = 1 := Polynomial.eq_one_of_monic_natDegree_zero hK (by omega)
    have hK0 : K.natDegree = 0 := by omega
    have hp0 : p = 0 := by
      ext j
      simp [Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT hp (by omega : K.natDegree ≤ j)]
    rw [hp0, hK1, Polynomial.zero_modByMonic]

/-- The quotient `v /ₘ K` of an element of `degreeLT n` by a monic `K` of degree `≤ n` lies in
`degreeLT (n − deg K)`. -/
theorem divByMonic_mem_degreeLT {K : (ZMod 2)[X]} (hK : K.Monic) {n : ℕ}
    (hn : K.natDegree ≤ n) (v : (ZMod 2)[X]) (hv : v ∈ Polynomial.degreeLT (ZMod 2) n) :
    v /ₘ K ∈ Polynomial.degreeLT (ZMod 2) (n - K.natDegree) := by
  by_cases hq : v /ₘ K = 0
  · rw [hq, Polynomial.mem_degreeLT, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · refine mem_degreeLT_of_natDegree_lt ?_
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, Polynomial.zero_divByMonic] at hq
      exact hq rfl
    have hvlt : v.natDegree < n := natDegree_lt_of_mem_degreeLT hv hv0
    by_cases hK0 : K.natDegree = 0
    · have hK1 : K = 1 := Polynomial.eq_one_of_monic_natDegree_zero hK hK0
      rw [hK1, Polynomial.divByMonic_one, Polynomial.natDegree_one, Nat.sub_zero]
      exact hvlt
    · have hdeg : (K * (v /ₘ K)).natDegree = K.natDegree + (v /ₘ K).natDegree :=
        Polynomial.natDegree_mul hK.ne_zero hq
      have hmod : (v %ₘ K).natDegree < K.natDegree :=
        Polynomial.natDegree_modByMonic_lt v hK
          (Char2Chowla.Part11.ne_one_of_one_le_natDegree (by omega : 1 ≤ K.natDegree))
      have hlt : (v %ₘ K).natDegree < (K * (v /ₘ K)).natDegree := by
        rw [hdeg]; omega
      have hv_eq : v = v %ₘ K + K * (v /ₘ K) := (Polynomial.modByMonic_add_div v K).symm
      have hvdeg : v.natDegree = K.natDegree + (v /ₘ K).natDegree := by
        calc v.natDegree = (v %ₘ K + K * (v /ₘ K)).natDegree := congrArg Polynomial.natDegree hv_eq
          _ = (K * (v /ₘ K) + v %ₘ K).natDegree := by rw [add_comm]
          _ = (K * (v /ₘ K)).natDegree :=
              Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
          _ = K.natDegree + (v /ₘ K).natDegree := hdeg
      rw [hvdeg] at hvlt
      omega

/-- `p₁ + K * p₂` lies in `degreeLT n` when `p₁ ∈ degreeLT (deg K)` and `p₂ ∈ degreeLT (n − deg K)`. -/
theorem add_mul_mem_degreeLT {K : (ZMod 2)[X]} (hK : K.Monic) {n : ℕ}
    (hn : K.natDegree ≤ n) (p₁ : (ZMod 2)[X]) (hp₁ : p₁ ∈ Polynomial.degreeLT (ZMod 2) K.natDegree)
    (p₂ : (ZMod 2)[X]) (hp₂ : p₂ ∈ Polynomial.degreeLT (ZMod 2) (n - K.natDegree)) :
    p₁ + K * p₂ ∈ Polynomial.degreeLT (ZMod 2) n := by
  refine add_mem (mem_degreeLT_mono hp₁ hn) ?_
  by_cases hp₂0 : p₂ = 0
  · rw [hp₂0, mul_zero, Polynomial.mem_degreeLT, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · refine mem_degreeLT_of_natDegree_lt ?_
    rw [Polynomial.natDegree_mul hK.ne_zero hp₂0]
    have hp₂lt := natDegree_lt_of_mem_degreeLT hp₂ hp₂0
    omega

/-- **Coset decomposition of `degreeLT n`.**  For a monic `K` of degree `≤ n`, the map
`v ↦ (v %ₘ K, v /ₘ K)` is a bijection `degreeLT n ≃ degreeLT (deg K) × degreeLT (n − deg K)`. -/
noncomputable def cosetEquiv {K : (ZMod 2)[X]} (hK : K.Monic) {n : ℕ} (hn : K.natDegree ≤ n) :
    Polynomial.degreeLT (ZMod 2) n ≃
      Polynomial.degreeLT (ZMod 2) K.natDegree × Polynomial.degreeLT (ZMod 2) (n - K.natDegree) where
  toFun v := (⟨v.1 %ₘ K, Char2Chowla.Part17e.modByMonic_mem_degreeLT' hK v.1⟩,
              ⟨v.1 /ₘ K, divByMonic_mem_degreeLT hK hn v.1 v.2⟩)
  invFun p := ⟨p.1.1 + K * p.2.1, add_mul_mem_degreeLT hK hn p.1.1 p.1.2 p.2.1 p.2.2⟩
  left_inv v := by
    apply Subtype.ext
    exact Polynomial.modByMonic_add_div v.1 K
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      show (p.1.1 + K * p.2.1) %ₘ K = p.1.1
      rw [Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hK).mpr (dvd_mul_right K p.2.1), add_zero]
      exact modByMonic_eq_self_of_mem_degreeLT hK p.1.2
    · apply Subtype.ext
      show (p.1.1 + K * p.2.1) /ₘ K = p.2.1
      set q : (ZMod 2)[X] := (p.1.1 + K * p.2.1) /ₘ K
      have hdiv : p.1.1 + K * p.2.1 = (p.1.1 + K * p.2.1) %ₘ K + K * q :=
        (Polynomial.modByMonic_add_div _ K).symm
      have hmod : (p.1.1 + K * p.2.1) %ₘ K = p.1.1 := by
        rw [Polynomial.add_modByMonic,
          (Polynomial.modByMonic_eq_zero_iff_dvd hK).mpr (dvd_mul_right K p.2.1), add_zero]
        exact modByMonic_eq_self_of_mem_degreeLT hK p.1.2
      rw [hmod] at hdiv
      have hmul : K * p.2.1 = K * q := by linear_combination hdiv
      exact (mul_left_cancel₀ hK.ne_zero hmul).symm

/-- **The constant-fibre CRT sum lemma.**  For a finite set `S` of pairwise coprime monic
polynomials of positive degree and a family of units `e P` modulo `P`, the sum over
`degreeLT n` (`n ≥ deg ∏ S`) of the product of the local factors at `(v · e P) %ₘ P` is
`2 ^ (n − deg ∏ S)` times the product of the local sums. -/
theorem sum_prod_unit_modByMonic (S : Finset (ZMod 2)[X])
    (hmonic : ∀ P ∈ S, P.Monic) (hdeg : ∀ P ∈ S, 1 ≤ P.natDegree)
    (hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q)
    (e : (ZMod 2)[X] → (ZMod 2)[X]) (he : ∀ P ∈ S, ∃ Q, (e P * Q) %ₘ P = 1)
    {n : ℕ} (hn : (∏ P ∈ S, P).natDegree ≤ n)
    (f : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) :
    (∑ v : Polynomial.degreeLT (ZMod 2) n, ∏ P ∈ S, f P ((v.1 * e P) %ₘ P)) =
      (2 : ℤ) ^ (n - (∏ P ∈ S, P).natDegree) *
        ∏ P ∈ S, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, f P u.1 := by
  set K : (ZMod 2)[X] := ∏ P ∈ S, P
  have hKmonic : K.Monic := monic_prod_of_monic S (fun P => P) hmonic
  have hpt : ∀ (v₀ x : (ZMod 2)[X]) (P : (ZMod 2)[X]), P ∈ S →
      ((v₀ + K * x) * e P) %ₘ P = (v₀ * e P) %ₘ P := by
    intro v₀ x P hP
    obtain ⟨c, hc⟩ : P ∣ K := Finset.dvd_prod_of_mem (fun Q => Q) hP
    refine Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub (hmonic P hP) ⟨c * (x * e P), ?_⟩
    calc (v₀ + K * x) * e P - v₀ * e P = K * (x * e P) := by ring
      _ = P * c * (x * e P) := by rw [hc]
      _ = P * (c * (x * e P)) := by ring
  have h1 : (∑ v : Polynomial.degreeLT (ZMod 2) n, ∏ P ∈ S, f P ((v.1 * e P) %ₘ P)) =
      ∑ p : Polynomial.degreeLT (ZMod 2) K.natDegree ×
        Polynomial.degreeLT (ZMod 2) (n - K.natDegree),
        ∏ P ∈ S, f P ((p.1.1 * e P) %ₘ P) := by
    refine Fintype.sum_equiv (cosetEquiv hKmonic hn)
      (fun v : Polynomial.degreeLT (ZMod 2) n => ∏ P ∈ S, f P ((v.1 * e P) %ₘ P))
      (fun p : Polynomial.degreeLT (ZMod 2) K.natDegree ×
        Polynomial.degreeLT (ZMod 2) (n - K.natDegree) => ∏ P ∈ S, f P ((p.1.1 * e P) %ₘ P))
      (fun v => ?_)
    show ∏ P ∈ S, f P ((v.1 * e P) %ₘ P) = ∏ P ∈ S, f P (((v.1 %ₘ K) * e P) %ₘ P)
    refine Finset.prod_congr rfl (fun P hP => congrArg (f P) ?_)
    have hrec := congrArg (fun x : (ZMod 2)[X] => (x * e P) %ₘ P)
      (Polynomial.modByMonic_add_div v.1 K).symm
    exact hrec.trans (hpt (v.1 %ₘ K) (v.1 /ₘ K) P hP)
  rw [h1, Fintype.sum_prod_type]
  have h2 : (∑ v₀ : Polynomial.degreeLT (ZMod 2) K.natDegree,
      ∑ x : Polynomial.degreeLT (ZMod 2) (n - K.natDegree),
        ∏ P ∈ S, f P ((v₀.1 * e P) %ₘ P)) =
      (2 : ℤ) ^ (n - K.natDegree) *
        ∑ v₀ : Polynomial.degreeLT (ZMod 2) K.natDegree,
          ∏ P ∈ S, f P ((v₀.1 * e P) %ₘ P) := by
    have hinner : ∀ v₀ : Polynomial.degreeLT (ZMod 2) K.natDegree,
        (∑ x : Polynomial.degreeLT (ZMod 2) (n - K.natDegree),
          ∏ P ∈ S, f P ((v₀.1 * e P) %ₘ P)) =
        (2 : ℤ) ^ (n - K.natDegree) * ∏ P ∈ S, f P ((v₀.1 * e P) %ₘ P) := by
      intro v₀
      rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2,
        nsmul_eq_mul]
      push_cast
      rfl
    simp_rw [hinner, ← Finset.mul_sum]
  rw [h2]
  have h3 := Char2Chowla.Part17e.sum_prod_crt S hmonic hdeg hcop f e he
  rw [h3]

/-- The two-variable form of the constant-fibre CRT sum lemma. -/
theorem sum_prod_unit_modByMonic_two (S : Finset (ZMod 2)[X])
    (hmonic : ∀ P ∈ S, P.Monic) (hdeg : ∀ P ∈ S, 1 ≤ P.natDegree)
    (hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q)
    (e : (ZMod 2)[X] → (ZMod 2)[X]) (he : ∀ P ∈ S, ∃ Q, (e P * Q) %ₘ P = 1)
    {n₁ n₂ : ℕ} (hn₁ : (∏ P ∈ S, P).natDegree ≤ n₁) (hn₂ : (∏ P ∈ S, P).natDegree ≤ n₂)
    (f : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ) :
    (∑ v : Polynomial.degreeLT (ZMod 2) n₁, ∑ w : Polynomial.degreeLT (ZMod 2) n₂,
      ∏ P ∈ S, f P ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)) =
      (2 : ℤ) ^ (n₁ + n₂ - 2 * (∏ P ∈ S, P).natDegree) *
        ∏ P ∈ S, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, f P u.1 t.1 := by
  set κ : ℕ := (∏ P ∈ S, P).natDegree
  have hinner : ∀ v : Polynomial.degreeLT (ZMod 2) n₁,
      (∑ w : Polynomial.degreeLT (ZMod 2) n₂,
        ∏ P ∈ S, f P ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)) =
      (2 : ℤ) ^ (n₂ - κ) * ∏ P ∈ S, ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        f P ((v.1 * e P) %ₘ P) t.1 :=
    fun v => sum_prod_unit_modByMonic S hmonic hdeg hcop e he hn₂
      (fun P t => f P ((v.1 * e P) %ₘ P) t)
  simp_rw [hinner, ← Finset.mul_sum]
  rw [sum_prod_unit_modByMonic S hmonic hdeg hcop e he hn₁
    (fun P u => ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, f P u t.1)]
  rw [← mul_assoc, ← pow_add]
  have hexp : n₂ - κ + (n₁ - κ) = n₁ + n₂ - 2 * κ := by omega
  rw [hexp]

/-! ## 2. Subgroup orthogonality and partial 2D Fourier inversion -/

/-- Swapping an outer pair of sums past a third. -/
theorem sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {M : Type*}
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  have h1 : (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  rw [h1]
  exact Finset.sum_comm

/-- A constant factor pulls out of a double sum. -/
theorem sum_sum_mul_const {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {R : Type*} [CommRing R]
    (f : ι₁ → ι₂ → R) (c : R) :
    (∑ x : ι₁, ∑ y : ι₂, f x y * c) = (∑ x : ι₁, ∑ y : ι₂, f x y) * c := by
  have h1 : (∑ x : ι₁, ∑ y : ι₂, f x y * c) = ∑ x : ι₁, (∑ y : ι₂, f x y) * c :=
    Finset.sum_congr rfl (fun x _ => (Finset.sum_mul Finset.univ (fun y => f x y) c).symm)
  rw [h1]
  exact (Finset.sum_mul Finset.univ (fun x => ∑ y : ι₂, f x y) c).symm

/-- A double sum of a product with two variable factors and a constant. -/
theorem sum_mul_const_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {R : Type*} [CommRing R]
    (f : ι₁ → R) (g : ι₂ → R) (c : R) :
    (∑ x : ι₁, ∑ y : ι₂, c * f x * g y) = (c * ∑ x : ι₁, f x) * ∑ y : ι₂, g y := by
  have h1 : (∑ x : ι₁, ∑ y : ι₂, c * f x * g y) = ∑ x : ι₁, c * f x * ∑ y : ι₂, g y :=
    Finset.sum_congr rfl (fun x _ =>
      (Finset.mul_sum Finset.univ (fun y => g y) (c * f x)).symm)
  rw [h1]
  have h2 : (∑ x : ι₁, c * f x * ∑ y : ι₂, g y) =
      (∑ x : ι₁, c * f x) * ∑ y : ι₂, g y :=
    (Finset.sum_mul Finset.univ (fun x => c * f x) (∑ y : ι₂, g y)).symm
  rw [h2]
  have h3 : (∑ x : ι₁, c * f x) = c * ∑ x : ι₁, f x :=
    (Finset.mul_sum Finset.univ f c).symm
  rw [h3]

open Classical in
/-- A filtered sum over `degreeLT d` by membership in `degreeLT n` (`n ≤ d`) is the sum over
`degreeLT n`. -/
theorem sum_filter_mem_degreeLT {d n : ℕ} (hn : n ≤ d)
    (f : Polynomial.degreeLT (ZMod 2) d → ℤ) :
    (∑ v : Polynomial.degreeLT (ZMod 2) d,
      (if v.1 ∈ Polynomial.degreeLT (ZMod 2) n then f v else 0)) =
    ∑ v : Polynomial.degreeLT (ZMod 2) n, f ⟨v.1, mem_degreeLT_mono v.2 hn⟩ := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun v hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Polynomial.degreeLT (ZMod 2) n))
    ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_univ _
  · intro v₁ _ v₂ _ heq
    exact Subtype.ext (congrArg (fun q : Polynomial.degreeLT (ZMod 2) n => q.1) heq)
  · intro v' _
    refine ⟨⟨v'.1, mem_degreeLT_mono v'.2 hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, v'.2⟩, Subtype.ext rfl⟩
  · intro v _
    rfl

open Classical in
/-- **Subgroup orthogonality for the residue character.**  For `v ∈ degreeLT (deg M)` the sum of
`resChar M (v · a)` over the subgroup `degreeLT n` (`n ≤ deg M`) is `2 ^ n` when
`v ∈ degreeLT (deg M − n)` and `0` otherwise. -/
theorem sum_resChar_subgroup {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree) {n : ℕ}
    (hn : n ≤ M.natDegree) (v : Polynomial.degreeLT (ZMod 2) M.natDegree) :
    (∑ a : Polynomial.degreeLT (ZMod 2) n, Char2Chowla.Part17d.resChar M (v.1 * a.1)) =
      if v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - n) then (2 : ℤ) ^ n else 0 := by
  by_cases hv : v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - n)
  · simp only [hv, ↓reduceIte]
    have hall : ∀ a : Polynomial.degreeLT (ZMod 2) n,
        Char2Chowla.Part17d.resChar M (v.1 * a.1) = 1 := by
      intro a
      have horth := (Char2Chowla.Part17d.orth_complement_degreeLT (H := 1) (v := v.1) (mA := n)
        hM h1 (by simp) (by simp; omega)).mpr
      have hmem : (v.1 * 1) %ₘ M ∈
          Polynomial.degreeLT (ZMod 2) ((1 : (ZMod 2)[X]).natDegree + M.natDegree - n) := by
        rw [mul_one, modByMonic_eq_self_of_mem_degreeLT hM v.2, Polynomial.natDegree_one,
          Nat.zero_add]
        exact hv
      have hz := horth hmem a.1 (by simp)
      rw [one_mul] at hz
      unfold Char2Chowla.Part17d.resChar
      rw [hz, Char2Chowla.Part2.signZ2_zero]
    rw [Finset.sum_congr rfl (fun a _ => hall a), Finset.sum_const, Finset.card_univ,
      Char2Chowla.Part16.card_degreeLT_zmod2, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · simp only [hv, ↓reduceIte]
    have hnot : ∃ a₀ ∈ Polynomial.degreeLT (ZMod 2) n,
        Char2Chowla.Part11.resInf (v.1 * a₀) M ≠ 0 := by
      by_contra hall
      apply hv
      have hall' : ∀ x ∈ Polynomial.degreeLT (ZMod 2) n,
          Char2Chowla.Part11.resInf (v.1 * x) M = 0 := by
        intro x hx
        by_contra hne
        exact hall ⟨x, hx, hne⟩
      have horth := (Char2Chowla.Part17d.orth_complement_degreeLT (H := 1) (v := v.1) (mA := n)
        hM h1 (by simp) (by simp; omega)).mp
      have hmem := horth (fun x hx => by simpa using hall' x (by simpa using hx))
      rw [mul_one, modByMonic_eq_self_of_mem_degreeLT hM v.2, Polynomial.natDegree_one,
        Nat.zero_add] at hmem
      exact hmem
    obtain ⟨a₀, ha₀mem, ha₀ne⟩ := hnot
    have ha₀neg : Char2Chowla.Part17d.resChar M (v.1 * a₀) = -1 :=
      Char2Chowla.Part17d.resChar_eq_neg_one_of_ne_zero ha₀ne
    set a₀' : Polynomial.degreeLT (ZMod 2) n := ⟨a₀, ha₀mem⟩
    set S : ℤ := ∑ a : Polynomial.degreeLT (ZMod 2) n,
      Char2Chowla.Part17d.resChar M (v.1 * a.1)
    have hshift : (∑ a : Polynomial.degreeLT (ZMod 2) n,
        Char2Chowla.Part17d.resChar M (v.1 * (a + a₀').1)) = S :=
      Fintype.sum_equiv (Equiv.addRight a₀')
        (fun a : Polynomial.degreeLT (ZMod 2) n =>
          Char2Chowla.Part17d.resChar M (v.1 * (a + a₀').1))
        (fun a : Polynomial.degreeLT (ZMod 2) n =>
          Char2Chowla.Part17d.resChar M (v.1 * a.1))
        (fun a => by
          have hcoe : ((a + a₀' : Polynomial.degreeLT (ZMod 2) n) : (ZMod 2)[X]) = a.1 + a₀ := by
            simp [a₀']
          have heq : ((Equiv.addRight a₀') a : Polynomial.degreeLT (ZMod 2) n) = a + a₀' := rfl
          rw [heq])
    have hS : S = -S := by
      calc S = ∑ a : Polynomial.degreeLT (ZMod 2) n,
              Char2Chowla.Part17d.resChar M (v.1 * (a + a₀').1) := hshift.symm
        _ = ∑ a : Polynomial.degreeLT (ZMod 2) n,
              -(Char2Chowla.Part17d.resChar M (v.1 * a.1)) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have hcoe : ((a + a₀' : Polynomial.degreeLT (ZMod 2) n) : (ZMod 2)[X]) = a.1 + a₀ := by
              simp [a₀']
            rw [hcoe, mul_add, Char2Chowla.Part17d.resChar_add, ha₀neg]
            ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    change S = 0
    omega

open Classical in
/-- The 2D Fourier transform of `G` for the residue character modulo `M`. -/
noncomputable def walsh2 (M : (ZMod 2)[X]) (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (v w : (ZMod 2)[X]) : ℤ :=
  ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
    ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
      G a.1 b.1 * Char2Chowla.Part17d.resChar M (v * a.1) *
        Char2Chowla.Part17d.resChar M (w * b.1)

open Classical in
/-- **Partial 2D Fourier inversion for the residue character.**  For a monic `M` of positive
degree, `nA, nB ≤ deg M` and `A₀, B₀ ∈ degreeLT (deg M)`, `2 ^ (2 deg M)` times the sum of `G`
over the affine sub-box `(A₀ + degreeLT nA) × (B₀ + degreeLT nB)` of `degreeLT (deg M)²` is
`2 ^ (nA + nB)` times the frequency sum of the 2D Fourier transform of `G` over
`degreeLT (deg M − nA) × degreeLT (deg M − nB)`. -/
theorem two_pow_mul_sum_frobBox_fourier {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hG : ∀ A B, G A B = G (A %ₘ M) (B %ₘ M))
    {nA nB : ℕ} (hnA : nA ≤ M.natDegree) (hnB : nB ≤ M.natDegree)
    (A₀ B₀ : Polynomial (ZMod 2)) :
    (2 : ℤ) ^ (2 * M.natDegree) *
      (∑ a : Polynomial.degreeLT (ZMod 2) nA, ∑ b : Polynomial.degreeLT (ZMod 2) nB,
        G (a.1 + A₀) (b.1 + B₀)) =
      (2 : ℤ) ^ (nA + nB) *
        ∑ v : Polynomial.degreeLT (ZMod 2) (M.natDegree - nA),
          ∑ w : Polynomial.degreeLT (ZMod 2) (M.natDegree - nB),
            walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
              Char2Chowla.Part17d.resChar M (w.1 * B₀) := by
  let F : Polynomial.degreeLT (ZMod 2) nA → Polynomial.degreeLT (ZMod 2) nB →
      Polynomial.degreeLT (ZMod 2) M.natDegree → Polynomial.degreeLT (ZMod 2) M.natDegree →
      Polynomial.degreeLT (ZMod 2) M.natDegree → Polynomial.degreeLT (ZMod 2) M.natDegree → ℤ :=
    fun a b v w b' a' =>
      G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * (a'.1 + (a.1 + A₀))) *
        Char2Chowla.Part17d.resChar M (w.1 * (b'.1 + (b.1 + B₀)))
  have hinv : ∀ (a : Polynomial.degreeLT (ZMod 2) nA) (b : Polynomial.degreeLT (ZMod 2) nB),
      (2 : ℤ) ^ (2 * M.natDegree) * G (a.1 + A₀) (b.1 + B₀) =
        ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, F a b v w b' a' := by
    intro a b
    have hA : (a.1 + A₀) %ₘ M ∈ Polynomial.degreeLT (ZMod 2) M.natDegree :=
      Char2Chowla.Part17e.modByMonic_mem_degreeLT' hM (a.1 + A₀)
    have hB : (b.1 + B₀) %ₘ M ∈ Polynomial.degreeLT (ZMod 2) M.natDegree :=
      Char2Chowla.Part17e.modByMonic_mem_degreeLT' hM (b.1 + B₀)
    have hper : G (a.1 + A₀) (b.1 + B₀) = G ((a.1 + A₀) %ₘ M) ((b.1 + B₀) %ₘ M) := hG _ _
    have hdvdA : M ∣ (a.1 + A₀) %ₘ M - (a.1 + A₀) :=
      Char2Chowla.Part17e.dvd_modByMonic_sub M (a.1 + A₀)
    have hdvdB : M ∣ (b.1 + B₀) %ₘ M - (b.1 + B₀) :=
      Char2Chowla.Part17e.dvd_modByMonic_sub M (b.1 + B₀)
    rw [hper, (Char2Chowla.Part17d.resChar_fourier_inversion hM h1 G
      ⟨(a.1 + A₀) %ₘ M, hA⟩ ⟨(b.1 + B₀) %ₘ M, hB⟩).symm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ =>
      Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ => ?_))))
    have hψA : Char2Chowla.Part17d.resChar M (v.1 * (a'.1 + (a.1 + A₀) %ₘ M)) =
        Char2Chowla.Part17d.resChar M (v.1 * (a'.1 + (a.1 + A₀))) := by
      refine Char2Chowla.Part17e.resChar_eq_of_dvd_sub hM h1 ?_
      have hsub : v.1 * (a'.1 + (a.1 + A₀) %ₘ M) - v.1 * (a'.1 + (a.1 + A₀)) =
          ((a.1 + A₀) %ₘ M - (a.1 + A₀)) * v.1 := by ring
      rw [hsub]
      exact dvd_mul_of_dvd_left hdvdA v.1
    have hψB : Char2Chowla.Part17d.resChar M (w.1 * (b'.1 + (b.1 + B₀) %ₘ M)) =
        Char2Chowla.Part17d.resChar M (w.1 * (b'.1 + (b.1 + B₀))) := by
      refine Char2Chowla.Part17e.resChar_eq_of_dvd_sub hM h1 ?_
      have hsub : w.1 * (b'.1 + (b.1 + B₀) %ₘ M) - w.1 * (b'.1 + (b.1 + B₀)) =
          ((b.1 + B₀) %ₘ M - (b.1 + B₀)) * w.1 := by ring
      rw [hsub]
      exact dvd_mul_of_dvd_left hdvdB w.1
    rw [hψA, hψB]
  have hLHS : (2 : ℤ) ^ (2 * M.natDegree) *
      (∑ a : Polynomial.degreeLT (ZMod 2) nA, ∑ b : Polynomial.degreeLT (ZMod 2) nB,
        G (a.1 + A₀) (b.1 + B₀)) =
      ∑ a : Polynomial.degreeLT (ZMod 2) nA, ∑ b : Polynomial.degreeLT (ZMod 2) nB,
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, F a b v w b' a' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => hinv a b)
  rw [hLHS]
  have hswap : (∑ a : Polynomial.degreeLT (ZMod 2) nA,
      ∑ b : Polynomial.degreeLT (ZMod 2) nB,
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, F a b v w b' a') =
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a : Polynomial.degreeLT (ZMod 2) nA,
      ∑ b : Polynomial.degreeLT (ZMod 2) nB, F a b v w b' a' := by
    calc (∑ a, ∑ b, ∑ v, ∑ w, ∑ b', ∑ a', F a b v w b' a')
        = ∑ v, ∑ a, ∑ b, ∑ w, ∑ b', ∑ a', F a b v w b' a' :=
          sum_swap3 (fun a b v => ∑ w, ∑ b', ∑ a', F a b v w b' a')
      _ = ∑ v, ∑ w, ∑ a, ∑ b, ∑ b', ∑ a', F a b v w b' a' :=
          Finset.sum_congr rfl (fun v _ =>
            sum_swap3 (fun a b w => ∑ b', ∑ a', F a b v w b' a'))
      _ = ∑ v, ∑ w, ∑ b', ∑ a, ∑ b, ∑ a', F a b v w b' a' :=
          Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ =>
            sum_swap3 (fun a b b' => ∑ a', F a b v w b' a')))
      _ = ∑ v, ∑ w, ∑ b', ∑ a', ∑ a, ∑ b, F a b v w b' a' :=
          Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ =>
            Finset.sum_congr rfl (fun b' _ => sum_swap3 (fun a b a' => F a b v w b' a'))))
  rw [hswap]
  have hinner : ∀ v w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∀ b' a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      (∑ a : Polynomial.degreeLT (ZMod 2) nA, ∑ b : Polynomial.degreeLT (ZMod 2) nB,
        F a b v w b' a') =
      (G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
        Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
        Char2Chowla.Part17d.resChar M (v.1 * A₀) *
        Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (∑ a : Polynomial.degreeLT (ZMod 2) nA,
          Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
        (∑ b : Polynomial.degreeLT (ZMod 2) nB,
          Char2Chowla.Part17d.resChar M (w.1 * b.1)) := by
    intro v w b' a'
    have hpt : ∀ (a : Polynomial.degreeLT (ZMod 2) nA)
        (b : Polynomial.degreeLT (ZMod 2) nB), F a b v w b' a' =
        (G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
          Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
          Char2Chowla.Part17d.resChar M (v.1 * A₀) *
          Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
          Char2Chowla.Part17d.resChar M (v.1 * a.1) *
          Char2Chowla.Part17d.resChar M (w.1 * b.1) := by
      intro a b
      dsimp only [F]
      have hv1 : Char2Chowla.Part17d.resChar M (v.1 * (a'.1 + (a.1 + A₀))) =
          Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
            Char2Chowla.Part17d.resChar M (v.1 * a.1) *
            Char2Chowla.Part17d.resChar M (v.1 * A₀) := by
        rw [mul_add, mul_add, Char2Chowla.Part17d.resChar_add,
          Char2Chowla.Part17d.resChar_add]
        ring
      have hw1 : Char2Chowla.Part17d.resChar M (w.1 * (b'.1 + (b.1 + B₀))) =
          Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
            Char2Chowla.Part17d.resChar M (w.1 * b.1) *
            Char2Chowla.Part17d.resChar M (w.1 * B₀) := by
        rw [mul_add, mul_add, Char2Chowla.Part17d.resChar_add,
          Char2Chowla.Part17d.resChar_add]
        ring
      rw [hv1, hw1]
      ring
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hpt a b))]
    set c : ℤ := G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
      Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
      Char2Chowla.Part17d.resChar M (v.1 * A₀) *
      Char2Chowla.Part17d.resChar M (w.1 * B₀)
    have h1 : (∑ a : Polynomial.degreeLT (ZMod 2) nA, ∑ b : Polynomial.degreeLT (ZMod 2) nB,
        c * Char2Chowla.Part17d.resChar M (v.1 * a.1) *
          Char2Chowla.Part17d.resChar M (w.1 * b.1)) =
        ∑ a : Polynomial.degreeLT (ZMod 2) nA, c * Char2Chowla.Part17d.resChar M (v.1 * a.1) *
          ∑ b : Polynomial.degreeLT (ZMod 2) nB, Char2Chowla.Part17d.resChar M (w.1 * b.1) :=
      Finset.sum_congr rfl (fun a _ => (Finset.mul_sum Finset.univ
        (fun b : Polynomial.degreeLT (ZMod 2) nB => Char2Chowla.Part17d.resChar M (w.1 * b.1))
        (c * Char2Chowla.Part17d.resChar M (v.1 * a.1))).symm)
    rw [h1]
    have h2 : (∑ a : Polynomial.degreeLT (ZMod 2) nA, c * Char2Chowla.Part17d.resChar M (v.1 * a.1) *
        ∑ b : Polynomial.degreeLT (ZMod 2) nB, Char2Chowla.Part17d.resChar M (w.1 * b.1)) =
        (∑ a : Polynomial.degreeLT (ZMod 2) nA, c * Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
          ∑ b : Polynomial.degreeLT (ZMod 2) nB, Char2Chowla.Part17d.resChar M (w.1 * b.1) :=
      (Finset.sum_mul Finset.univ
        (fun a : Polynomial.degreeLT (ZMod 2) nA => c * Char2Chowla.Part17d.resChar M (v.1 * a.1))
        (∑ b : Polynomial.degreeLT (ZMod 2) nB, Char2Chowla.Part17d.resChar M (w.1 * b.1))).symm
    rw [h2]
    have h3 : (∑ a : Polynomial.degreeLT (ZMod 2) nA, c * Char2Chowla.Part17d.resChar M (v.1 * a.1)) =
        c * ∑ a : Polynomial.degreeLT (ZMod 2) nA, Char2Chowla.Part17d.resChar M (v.1 * a.1) :=
      (Finset.mul_sum Finset.univ
        (fun a : Polynomial.degreeLT (ZMod 2) nA => Char2Chowla.Part17d.resChar M (v.1 * a.1)) c).symm
    rw [h3]
  have hS1 : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a : Polynomial.degreeLT (ZMod 2) nA,
      ∑ b : Polynomial.degreeLT (ZMod 2) nB, F a b v w b' a') =
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
          Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
          Char2Chowla.Part17d.resChar M (v.1 * A₀) *
          Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (∑ a : Polynomial.degreeLT (ZMod 2) nA,
          Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
        (∑ b : Polynomial.degreeLT (ZMod 2) nB,
          Char2Chowla.Part17d.resChar M (w.1 * b.1)) := by
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ =>
      Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ => hinner v w b' a'))))
  rw [hS1]
  have hS2 : ∀ v w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      (∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
          (G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
            Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
            Char2Chowla.Part17d.resChar M (v.1 * A₀) *
            Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
          (∑ a : Polynomial.degreeLT (ZMod 2) nA,
            Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
          (∑ b : Polynomial.degreeLT (ZMod 2) nB,
            Char2Chowla.Part17d.resChar M (w.1 * b.1))) =
      (walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
        Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (∑ a : Polynomial.degreeLT (ZMod 2) nA,
          Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
        (∑ b : Polynomial.degreeLT (ZMod 2) nB,
          Char2Chowla.Part17d.resChar M (w.1 * b.1)) := by
    intro v w
    let f : Polynomial.degreeLT (ZMod 2) M.natDegree →
        Polynomial.degreeLT (ZMod 2) M.natDegree → ℤ := fun b' a' =>
      G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
        Char2Chowla.Part17d.resChar M (w.1 * b'.1)
    set C' : ℤ := Char2Chowla.Part17d.resChar M (v.1 * A₀) *
      Char2Chowla.Part17d.resChar M (w.1 * B₀) *
      (∑ a : Polynomial.degreeLT (ZMod 2) nA, Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
      (∑ b : Polynomial.degreeLT (ZMod 2) nB, Char2Chowla.Part17d.resChar M (w.1 * b.1))
    have h1 : (∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
          (G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
            Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
            Char2Chowla.Part17d.resChar M (v.1 * A₀) *
            Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
          (∑ a : Polynomial.degreeLT (ZMod 2) nA,
            Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
          (∑ b : Polynomial.degreeLT (ZMod 2) nB,
            Char2Chowla.Part17d.resChar M (w.1 * b.1))) =
        ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
          ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, f b' a' * C' := by
      refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ => ?_))
      dsimp only [f, C']
      ring
    rw [h1]
    have h2 : (∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, f b' a' * C') =
        (∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
          ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, f b' a') * C' := by
      have hi : ∀ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
          (∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, f b' a' * C') =
          (∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree, f b' a') * C' :=
        fun b' => (Finset.sum_mul Finset.univ (fun a' => f b' a') C').symm
      rw [Finset.sum_congr rfl (fun b' _ => hi b')]
      exact (Finset.sum_mul Finset.univ (fun b' => ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
        f b' a') C').symm
    rw [h2]
    dsimp only [f, C']
    rw [walsh2]
    ring
  have hS3 : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ b' : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a' : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (G a'.1 b'.1 * Char2Chowla.Part17d.resChar M (v.1 * a'.1) *
          Char2Chowla.Part17d.resChar M (w.1 * b'.1) *
          Char2Chowla.Part17d.resChar M (v.1 * A₀) *
          Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (∑ a : Polynomial.degreeLT (ZMod 2) nA,
          Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
        (∑ b : Polynomial.degreeLT (ZMod 2) nB,
          Char2Chowla.Part17d.resChar M (w.1 * b.1))) =
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
        Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (∑ a : Polynomial.degreeLT (ZMod 2) nA,
          Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
        (∑ b : Polynomial.degreeLT (ZMod 2) nB,
          Char2Chowla.Part17d.resChar M (w.1 * b.1)) :=
    Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => hS2 v w))
  rw [hS3]
  have hsub : ∀ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      (∑ a : Polynomial.degreeLT (ZMod 2) nA,
        Char2Chowla.Part17d.resChar M (v.1 * a.1)) =
      if v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA) then (2 : ℤ) ^ nA else 0 :=
    fun v => sum_resChar_subgroup hM h1 hnA v
  have hsub' : ∀ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      (∑ b : Polynomial.degreeLT (ZMod 2) nB,
        Char2Chowla.Part17d.resChar M (w.1 * b.1)) =
      if w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB) then (2 : ℤ) ^ nB else 0 :=
    fun w => sum_resChar_subgroup hM h1 hnB w
  have hzero : ∀ v w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      (if v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA) then (2 : ℤ) ^ nA else 0) *
        (if w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB) then (2 : ℤ) ^ nB else 0) =
      (if v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA) then
        (if w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB) then (2 : ℤ) ^ (nA + nB) else 0)
       else 0) := by
    intro v w
    by_cases hv : v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA)
    · by_cases hw : w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB)
      · simp [hv, hw, pow_add]
      · simp [hv, hw]
    · simp [hv]
  have hS4 : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
        Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (∑ a : Polynomial.degreeLT (ZMod 2) nA,
          Char2Chowla.Part17d.resChar M (v.1 * a.1)) *
        (∑ b : Polynomial.degreeLT (ZMod 2) nB,
          Char2Chowla.Part17d.resChar M (w.1 * b.1))) =
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
        Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (if v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA) then
          (if w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB) then (2 : ℤ) ^ (nA + nB) else 0)
         else 0) :=
    Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => by
      rw [hsub v, hsub' w, ← hzero v w]; ring))
  rw [hS4]
  have hsum1 : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
          Char2Chowla.Part17d.resChar M (w.1 * B₀)) *
        (if v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA) then
          (if w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB) then (2 : ℤ) ^ (nA + nB)
           else 0)
         else 0)) =
      (2 : ℤ) ^ (nA + nB) *
        ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
          (if v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA) then
            ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
              (if w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB) then
                walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
                  Char2Chowla.Part17d.resChar M (w.1 * B₀)
               else 0)
           else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : v.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nA)
    · simp only [hv, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hw : w.1 ∈ Polynomial.degreeLT (ZMod 2) (M.natDegree - nB)
      · simp only [hw, ↓reduceIte]
        ring
      · simp only [hw, ↓reduceIte]
        ring
    · simp only [hv, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hsum1]
  congr 1
  rw [sum_filter_mem_degreeLT (Nat.sub_le _ _)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [sum_filter_mem_degreeLT (Nat.sub_le _ _)]

/-! ## 3. The local Walsh transform at a prime and the double-Frobenius bridge -/

/-- The local 2D Walsh transform on `AdjoinRoot P × AdjoinRoot P` appearing in
`Part17d.DoubleFrobCRTFactorizationProp`. -/
noncomputable def walshAdjoin (P : (ZMod 2)[X]) (hP : P.Monic)
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (p₁ p₂ : AdjoinRoot P) : ℤ :=
  ∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
    ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
      χ P a.1 b.1 * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
        (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1))

/-- The local `L^∞`/`L¹` bounds on `walshAdjoin` supplied by
`Part17d.DoubleFrobCRTFactorizationProp`. -/
def LocalWalshBounds (P : (ZMod 2)[X]) (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ) : Prop :=
  ∀ (hP : P.Monic) (hIrr : Irreducible P),
    letI : Fact (Irreducible P) := ⟨hIrr⟩
    letI : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    letI : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
    (∀ u v, |walshAdjoin P hP χ u v| ≤ 4 * (Fintype.card (AdjoinRoot P) : ℤ)) ∧
    ((∑ p : AdjoinRoot P × AdjoinRoot P,
      (|walshAdjoin P hP χ p.1 p.2| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
        (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (2 / 3 : ℝ))

/-- The derivative of an irreducible polynomial over `𝔽₂` is nonzero. -/
theorem derivative_ne_zero_of_irreducible {P : (ZMod 2)[X]} (hIrr : Irreducible P) :
    Polynomial.derivative P ≠ 0 := by
  intro h0
  have hB : (Char2Chowla.Part5.split1 P) ^ 2 = 0 := by
    have h1' : Polynomial.derivative P = (Char2Chowla.Part5.split1 P) ^ 2 := by
      have he := congrArg Polynomial.derivative (Char2Chowla.Part5.frobenius_split_exists P)
      rw [he, Char2Chowla.Part2.double_frobenius_derivative]
    rw [← h1', h0]
  have hB0 : Char2Chowla.Part5.split1 P = 0 := sq_eq_zero_iff.mp hB
  have hP2 : P = (Char2Chowla.Part5.split0 P) ^ 2 := by
    have he := Char2Chowla.Part5.frobenius_split_exists P
    rw [hB0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
    exact he
  have hfac : P = Char2Chowla.Part5.split0 P * Char2Chowla.Part5.split0 P :=
    hP2.trans (sq (Char2Chowla.Part5.split0 P))
  have hunit : IsUnit (Char2Chowla.Part5.split0 P) := (hIrr.isUnit_or_isUnit hfac).elim id id
  have hunitP : IsUnit P := Eq.mp (congrArg IsUnit hfac.symm) (hunit.mul hunit)
  exact hIrr.not_isUnit hunitP

/-- An inverse of the derivative modulo an irreducible `P`. -/
theorem exists_inv_derivative {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (hIrr : Irreducible P) :
    ∃ ι : (ZMod 2)[X], (ι * Polynomial.derivative P) %ₘ P = 1 := by
  have : Fact (Irreducible P) := ⟨hIrr⟩
  have hder : Polynomial.derivative P ≠ 0 := derivative_ne_zero_of_irreducible hIrr
  have hQdeg : (Polynomial.derivative P).natDegree < P.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  have hmkQ : AdjoinRoot.mk P (Polynomial.derivative P) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt hP hder hQdeg
  have hsurj : ∀ x : AdjoinRoot P, ∃ wrep : (ZMod 2)[X], x = AdjoinRoot.mk P wrep :=
    fun x => AdjoinRoot.induction_on P x (fun r => ⟨r, rfl⟩)
  obtain ⟨wrep, hw⟩ := hsurj ((AdjoinRoot.mk P (Polynomial.derivative P))⁻¹)
  have hkey : AdjoinRoot.mk P (wrep * Polynomial.derivative P) = 1 := by
    rw [map_mul, ← hw, mul_comm]
    exact mul_inv_cancel₀ hmkQ
  have hdvd : P ∣ wrep * Polynomial.derivative P - 1 := by
    have h1' : AdjoinRoot.mk P (wrep * Polynomial.derivative P) = AdjoinRoot.mk P 1 := by
      rw [hkey, map_one]
    exact AdjoinRoot.mk_eq_mk.mp h1'
  refine ⟨wrep, ?_⟩
  have hz : (wrep * Polynomial.derivative P - 1) %ₘ P = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr hdvd
  have h1mod : (1 : (ZMod 2)[X]) %ₘ P = 1 :=
    Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hP
      (by rw [Polynomial.natDegree_one]; omega)
  have hsub : (wrep * Polynomial.derivative P) %ₘ P - 1 = 0 := by
    have hsub' : (wrep * Polynomial.derivative P) %ₘ P - (1 : (ZMod 2)[X]) %ₘ P = 0 := by
      rw [← Polynomial.sub_modByMonic, hz]
    rwa [h1mod] at hsub'
  exact sub_eq_zero.mp hsub

/-- The residue of `P' · ι · X` modulo `P` equals the residue of `X` when `ι · P' ≡ 1`. -/
theorem resInf_derivative_mul {P ι X : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (hι : (ι * Polynomial.derivative P) %ₘ P = 1) :
    Char2Chowla.Part11.resInf (Polynomial.derivative P * (ι * X)) P =
      Char2Chowla.Part11.resInf X P := by
  have hdvd : P ∣ ι * Polynomial.derivative P - 1 :=
    Char2Chowla.Part17e.dvd_sub_one_of_modByMonic_eq_one hP h1 hι
  obtain ⟨q, hq⟩ := hdvd
  refine Char2Chowla.Part17b.resInf_eq_of_dvd_sub hP h1 ⟨q * X, ?_⟩
  have hmul : Polynomial.derivative P * (ι * X) - X =
      (ι * Polynomial.derivative P - 1) * X := by ring
  rw [hmul, hq]
  ring

/-- **The bridge between `Part17e.localWalsh` and the double-Frobenius local Walsh transform.**
With `ι · P' ≡ 1 (mod P)`, `localWalsh P χ u t` is the local Walsh transform `walshAdjoin` at
`(mk P (ι u), mk P (ι t))`. -/
theorem localWalsh_eq_walshAdjoin {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    {ι : (ZMod 2)[X]} (hι : (ι * Polynomial.derivative P) %ₘ P = 1) (u t : (ZMod 2)[X]) :
    Char2Chowla.Part17e.localWalsh P χ u t =
      walshAdjoin P hP χ (AdjoinRoot.mk P (ι * u)) (AdjoinRoot.mk P (ι * t)) := by
  unfold Char2Chowla.Part17e.localWalsh walshAdjoin
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  have hmk : AdjoinRoot.mk P (ι * u) * AdjoinRoot.mk P a.1 +
      AdjoinRoot.mk P (ι * t) * AdjoinRoot.mk P b.1 =
      AdjoinRoot.mk P (ι * (u * a.1) + ι * (t * b.1)) := by
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    ring
  rw [hmk, Char2Chowla.Part17b.trE_mk hP h1]
  have hres : Char2Chowla.Part11.resInf
      (Polynomial.derivative P * (ι * (u * a.1) + ι * (t * b.1))) P =
      Char2Chowla.Part11.resInf (u * a.1 + t * b.1) P := by
    have hX : Polynomial.derivative P * (ι * (u * a.1) + ι * (t * b.1)) =
        Polynomial.derivative P * (ι * (u * a.1 + t * b.1)) := by ring
    rw [hX]
    exact resInf_derivative_mul hP h1 hι
  rw [hres]
  unfold Char2Chowla.Part17d.resChar
  rw [mul_assoc, ← Char2Chowla.Part2.signZ2_add, ← Char2Chowla.Part11.resInf_add]

/-- **The `L^∞` bound for `localWalsh` at a prime not dividing the shift.** -/
theorem abs_localWalsh_le_four {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (hIrr : Irreducible P) (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hb : LocalWalshBounds P χ) (u t : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh P χ u t| ≤ 4 * (2 : ℤ) ^ P.natDegree := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  obtain ⟨hinf, _⟩ := hb hP hIrr
  obtain ⟨ι, hι⟩ := exists_inv_derivative hP h1 hIrr
  rw [localWalsh_eq_walshAdjoin hP h1 χ hι u t]
  have h := hinf (AdjoinRoot.mk P (ι * u)) (AdjoinRoot.mk P (ι * t))
  rwa [Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP] at h

/-- The bijection `degreeLT (deg P) ≃ AdjoinRoot P`, `u ↦ mk P (ι · u)`, for a monic `P` and a
unit `ι` modulo `P`. -/
noncomputable def degLTEquivAdjoinRootMul {P ι : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (hι : (ι * Polynomial.derivative P) %ₘ P = 1)
    [Fintype (AdjoinRoot P)] [DecidableEq (AdjoinRoot P)] :
    Polynomial.degreeLT (ZMod 2) P.natDegree ≃ AdjoinRoot P := by
  refine Equiv.ofBijective (fun u : Polynomial.degreeLT (ZMod 2) P.natDegree =>
    AdjoinRoot.mk P (ι * u.1)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ h
    dsimp only at h
    have hdvd : P ∣ ι * u₁.1 - ι * u₂.1 := AdjoinRoot.mk_eq_mk.mp h
    have hdvd2 : P ∣ (ι * Polynomial.derivative P - 1) * (u₁.1 - u₂.1) :=
      dvd_mul_of_dvd_left
        (Char2Chowla.Part17e.dvd_sub_one_of_modByMonic_eq_one hP h1 hι) _
    have hdvd3 : P ∣ u₁.1 - u₂.1 := by
      have hsum : u₁.1 - u₂.1 = (ι * u₁.1 - ι * u₂.1) * Polynomial.derivative P -
          (ι * Polynomial.derivative P - 1) * (u₁.1 - u₂.1) := by ring
      rw [hsum]
      exact dvd_sub (dvd_mul_of_dvd_left hdvd _) hdvd2
    exact Subtype.ext (sub_eq_zero.mp
      (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hP (sub_mem u₁.2 u₂.2) hdvd3))
  · rw [Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP]

/-- **The `L¹` bound for `localWalsh` at a prime not dividing the shift.** -/
theorem sum_abs_localWalsh_le {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (hIrr : Irreducible P) (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hb : LocalWalshBounds P χ) :
    (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Char2Chowla.Part17e.localWalsh P χ u.1 t.1| : ℝ)) ≤
      (2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  let _ : DecidableEq (AdjoinRoot P) := Classical.decEq _
  obtain ⟨_, hl1⟩ := hb hP hIrr
  obtain ⟨ι, hι⟩ := exists_inv_derivative hP h1 hIrr
  let E := degLTEquivAdjoinRootMul hP h1 hι
  have hE : ∀ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      E u = AdjoinRoot.mk P (ι * u.1) := fun _ => rfl
  have hstep1 : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Char2Chowla.Part17e.localWalsh P χ u.1 t.1| : ℝ)) =
      ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|walshAdjoin P hP χ (E u) (E t)| : ℝ) := by
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => ?_))
    rw [localWalsh_eq_walshAdjoin hP h1 χ hι u.1 t.1, hE u, hE t]
  rw [hstep1]
  have hstep3 : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|walshAdjoin P hP χ (E u) (E t)| : ℝ)) =
      ∑ p : AdjoinRoot P × AdjoinRoot P, (|walshAdjoin P hP χ p.1 p.2| : ℝ) := by
    have h1' : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|walshAdjoin P hP χ (E u) (E t)| : ℝ)) =
        ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : AdjoinRoot P, (|walshAdjoin P hP χ (E u) t| : ℝ) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      exact Fintype.sum_equiv E
        (fun t : Polynomial.degreeLT (ZMod 2) P.natDegree =>
          (|walshAdjoin P hP χ (E u) (E t)| : ℝ))
        (fun t : AdjoinRoot P => (|walshAdjoin P hP χ (E u) t| : ℝ))
        (fun t => by rw [hE t])
    rw [h1']
    refine (Fintype.sum_equiv E
      (fun u : Polynomial.degreeLT (ZMod 2) P.natDegree =>
        ∑ t : AdjoinRoot P, (|walshAdjoin P hP χ (E u) t| : ℝ))
      (fun u : AdjoinRoot P => ∑ t : AdjoinRoot P, (|walshAdjoin P hP χ u t| : ℝ))
      (fun u => rfl)).trans ?_
    exact (Fintype.sum_prod_type
      (fun p : AdjoinRoot P × AdjoinRoot P => (|walshAdjoin P hP χ p.1 p.2| : ℝ))).symm
  rw [hstep3]
  set q : ℝ := (Fintype.card (AdjoinRoot P) : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hl1' : ((∑ p : AdjoinRoot P × AdjoinRoot P,
      (|walshAdjoin P hP χ p.1 p.2| : ℝ)) / q) / q ^ 2 ≤ 2 / 3 := by
    have h := hl1
    rwa [← Finset.sum_div] at h
  have hS2 : (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|walshAdjoin P hP χ p.1 p.2| : ℝ)) ≤ (2 / 3 : ℝ) * q ^ 3 := by
    have h1 : (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|walshAdjoin P hP χ p.1 p.2| : ℝ)) / q ^ 3 ≤ 2 / 3 := by
      have h2 : ((∑ p : AdjoinRoot P × AdjoinRoot P,
          (|walshAdjoin P hP χ p.1 p.2| : ℝ)) / q) / q ^ 2 =
          (∑ p : AdjoinRoot P × AdjoinRoot P, (|walshAdjoin P hP χ p.1 p.2| : ℝ)) / q ^ 3 := by
        rw [div_div]
        congr 1
        ring
      rwa [h2] at hl1'
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq.le 3)
    have h3 : (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|walshAdjoin P hP χ p.1 p.2| : ℝ)) / q ^ 3 * q ^ 3 =
        ∑ p : AdjoinRoot P × AdjoinRoot P, (|walshAdjoin P hP χ p.1 p.2| : ℝ) :=
      div_mul_cancel₀ _ (by positivity)
    rwa [h3] at h2
  have hcard : q = (2 : ℝ) ^ P.natDegree := by
    have h := Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP
    have h' : (Fintype.card (AdjoinRoot P) : ℝ) = ((2 ^ P.natDegree : ℕ) : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) h
    have h'' : ((2 ^ P.natDegree : ℕ) : ℝ) = (2 : ℝ) ^ P.natDegree := by push_cast; rfl
    exact h'.trans h''
  rw [hcard] at hS2
  have h8 : (2 / 3 : ℝ) * ((2 : ℝ) ^ P.natDegree) ^ 3 =
      (2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
    rw [← pow_mul]
    congr 2
    omega
  rwa [h8] at hS2

/-- The trivial pointwise bound for `localWalsh`. -/
theorem abs_localWalsh_le_card_sq {P : (ZMod 2)[X]}
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hsup : ∀ A B, |χ P A B| ≤ 1) (u t : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh P χ u t| ≤ (2 : ℤ) ^ (2 * P.natDegree) := by
  unfold Char2Chowla.Part17e.localWalsh
  have hpt : ∀ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∀ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
      |χ P a.1 b.1 * Char2Chowla.Part17d.resChar P (u * a.1) *
        Char2Chowla.Part17d.resChar P (t * b.1)| ≤ 1 := by
    intro b a
    have h1' : |Char2Chowla.Part17d.resChar P (u * a.1)| = 1 := by
      unfold Char2Chowla.Part17d.resChar
      rcases Char2Chowla.Part17b.zmod2_dichotomy
        (Char2Chowla.Part11.resInf (u * a.1) P) with hz | ho
      · rw [hz, Char2Chowla.Part2.signZ2_zero]; decide
      · rw [ho, Char2Chowla.Part2.signZ2_one]; decide
    have h2' : |Char2Chowla.Part17d.resChar P (t * b.1)| = 1 := by
      unfold Char2Chowla.Part17d.resChar
      rcases Char2Chowla.Part17b.zmod2_dichotomy
        (Char2Chowla.Part11.resInf (t * b.1) P) with hz | ho
      · rw [hz, Char2Chowla.Part2.signZ2_zero]; decide
      · rw [ho, Char2Chowla.Part2.signZ2_one]; decide
    calc |χ P a.1 b.1 * Char2Chowla.Part17d.resChar P (u * a.1) *
          Char2Chowla.Part17d.resChar P (t * b.1)|
        = |χ P a.1 b.1| * |Char2Chowla.Part17d.resChar P (u * a.1)| *
            |Char2Chowla.Part17d.resChar P (t * b.1)| := by rw [abs_mul, abs_mul]
      _ = |χ P a.1 b.1| := by rw [h1', h2', mul_one, mul_one]
      _ ≤ 1 := hsup a.1 b.1
  have hsum1 : |∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        χ P a.1 b.1 * Char2Chowla.Part17d.resChar P (u * a.1) *
          Char2Chowla.Part17d.resChar P (t * b.1)| ≤
      ∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
          |χ P a.1 b.1 * Char2Chowla.Part17d.resChar P (u * a.1) *
            Char2Chowla.Part17d.resChar P (t * b.1)| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum (fun b _ => Finset.abs_sum_le_sum_abs _ _)
  refine le_trans hsum1 ?_
  have h2 : (∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        |χ P a.1 b.1 * Char2Chowla.Part17d.resChar P (u * a.1) *
          Char2Chowla.Part17d.resChar P (t * b.1)|) ≤
      ∑ _b : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ _a : Polynomial.degreeLT (ZMod 2) P.natDegree, (1 : ℤ) :=
    Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun a _ => hpt b a))
  refine le_trans h2 ?_
  have h3 : (∑ _b : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ _a : Polynomial.degreeLT (ZMod 2) P.natDegree, (1 : ℤ)) =
      (2 : ℤ) ^ (2 * P.natDegree) := by
    simp only [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2,
      nsmul_eq_mul, mul_one]
    push_cast
    rw [← pow_add, two_mul]
  exact le_of_eq h3

/-! ## 4. The Region IV fibre Plancherel bound -/

/-- Splitting a product over three disjoint filters. -/
theorem prod_split_three {ι : Type*} [DecidableEq ι] (s : Finset ι) (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] {α : Type*} [CommMonoid α] (f : ι → α) :
    (∏ x ∈ s, f x) = (∏ x ∈ s.filter p, f x) * (∏ x ∈ s.filter (fun x => ¬ p x ∧ q x), f x) *
      (∏ x ∈ s.filter (fun x => ¬ p x ∧ ¬ q x), f x) := by
  have h1 : s = s.filter p ∪ (s.filter (fun x => ¬ p x ∧ q x) ∪
      s.filter (fun x => ¬ p x ∧ ¬ q x)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hp : p x
      · exact Or.inl ⟨hx, hp⟩
      · by_cases hq : q x
        · exact Or.inr (Or.inl ⟨hx, hp, hq⟩)
        · exact Or.inr (Or.inr ⟨hx, hp, hq⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩) <;> exact hx
  have hd1 : Disjoint (s.filter p) (s.filter (fun x => ¬ p x ∧ q x) ∪
      s.filter (fun x => ¬ p x ∧ ¬ q x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_union] at hx1 hx2
    rcases hx2 with h2 | h2
    · exact h2.2.1 hx1.2
    · exact h2.2.1 hx1.2
  have hd2 : Disjoint (s.filter (fun x => ¬ p x ∧ q x))
      (s.filter (fun x => ¬ p x ∧ ¬ q x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hx2.2.2 hx1.2.2
  conv_lhs => rw [h1]
  rw [Finset.prod_union hd1, Finset.prod_union hd2]
  simp only [mul_assoc]

/-- The phase factors of the residue character have absolute value `1`. -/
theorem abs_resChar_eq_one {M : (ZMod 2)[X]} (N : (ZMod 2)[X]) :
    |Char2Chowla.Part17d.resChar M N| = 1 := by
  unfold Char2Chowla.Part17d.resChar
  rcases Char2Chowla.Part17b.zmod2_dichotomy (Char2Chowla.Part11.resInf N M) with hz | ho
  · rw [hz, Char2Chowla.Part2.signZ2_zero]
    decide
  · rw [ho, Char2Chowla.Part2.signZ2_one]
    decide

/-- The absolute value of the frequency sum of the 2D Fourier transform with phase factors is at
most the sum of the absolute values. -/
theorem abs_sum_walsh2_phase_le {M : (ZMod 2)[X]}
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) {n₁ n₂ : ℕ} (A₀ B₀ : (ZMod 2)[X]) :
    |∑ v : Polynomial.degreeLT (ZMod 2) n₁, ∑ w : Polynomial.degreeLT (ZMod 2) n₂,
      walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
        Char2Chowla.Part17d.resChar M (w.1 * B₀)| ≤
    ∑ v : Polynomial.degreeLT (ZMod 2) n₁, ∑ w : Polynomial.degreeLT (ZMod 2) n₂,
      |walsh2 M G v.1 w.1| := by
  have hpt : ∀ v : Polynomial.degreeLT (ZMod 2) n₁, ∀ w : Polynomial.degreeLT (ZMod 2) n₂,
      |walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
        Char2Chowla.Part17d.resChar M (w.1 * B₀)| = |walsh2 M G v.1 w.1| := by
    intro v w
    rw [abs_mul, abs_mul, abs_resChar_eq_one, abs_resChar_eq_one, mul_one, mul_one]
  calc |∑ v : Polynomial.degreeLT (ZMod 2) n₁, ∑ w : Polynomial.degreeLT (ZMod 2) n₂,
          walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
            Char2Chowla.Part17d.resChar M (w.1 * B₀)|
      ≤ ∑ v : Polynomial.degreeLT (ZMod 2) n₁,
          |∑ w : Polynomial.degreeLT (ZMod 2) n₂,
            walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
              Char2Chowla.Part17d.resChar M (w.1 * B₀)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : Polynomial.degreeLT (ZMod 2) n₁, ∑ w : Polynomial.degreeLT (ZMod 2) n₂,
          |walsh2 M G v.1 w.1 * Char2Chowla.Part17d.resChar M (v.1 * A₀) *
            Char2Chowla.Part17d.resChar M (w.1 * B₀)| :=
        Finset.sum_le_sum (fun v _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ v : Polynomial.degreeLT (ZMod 2) n₁, ∑ w : Polynomial.degreeLT (ZMod 2) n₂,
          |walsh2 M G v.1 w.1| := by
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => hpt v w))

open Classical in
/-- **The Region IV fibre Plancherel bound.**

For `F₁` of degree `d ≥ mA = (m + 1) / 2` whose smooth part has degree `≤ d − mA`, and assuming
the double-Frobenius CRT factorization bridge `DoubleFrobCRTFactorizationProp`, the box sum over
the monic degree-`m` polynomials is bounded by
`2 ^ (d + deg H + deg h₀) · 4 ^ (m / (y + 1)) · (2 / 3) ^ ω_smooth(y, h₀, M₁)`. -/
theorem region_IV_fiber_plancherel_bound
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y)
    (F₁ : Polynomial.degreeLT (ZMod 2) m) (hF₁0 : F₁.1 ≠ 0)
    (hK : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree + h₀.natDegree ≤ m / 2)
    (hmA : (m + 1) / 2 ≤ F₁.1.natDegree)
    (hsm : (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤ F₁.1.natDegree - (m + 1) / 2)
    (hfrob : Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1) :
    |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      (2 : ℝ) ^ (F₁.1.natDegree + (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree + h₀.natDegree) *
        (4 : ℝ) ^ (m / (y + 1)) *
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
  set d : ℕ := F₁.1.natDegree
  set H : (ZMod 2)[X] := Char2Chowla.Part17a.sqfullPart F₁.1
  set M : (ZMod 2)[X] := Char2Chowla.Part17a.sqfreePart F₁.1
  set S' : Finset (ZMod 2)[X] := Char2Chowla.Part17a.irredSupp M
  set mA : ℕ := (m + 1) / 2
  set mB : ℕ := m / 2
  set nA : ℕ := d - mA
  set nB : ℕ := d - mB
  have hmAB : mA + mB = m := by omega
  have hd1 : 1 ≤ d := by omega
  have hF₁monic : F₁.1.Monic := Char2Chowla.Part17a.monic_of_ne_zero hF₁0
  have hM0 : M ≠ 0 := Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1
  have hH0 : H ≠ 0 := Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1
  have hHmonic : H.Monic := Char2Chowla.Part17a.monic_of_ne_zero hH0
  have hfacF : F₁.1 = M * H := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
  have hdegF : d = M.natDegree + H.natDegree := by
    change F₁.1.natDegree = M.natDegree + H.natDegree
    rw [hfacF, Polynomial.natDegree_mul hM0 hH0]
  have hdlt : d < m := natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
  have hK' : H.natDegree ≤ m / 2 := by omega
  have hy1 : 0 < y + 1 := by omega
  have hS'eq : S' = (Char2Chowla.Part17a.irredSupp F₁.1).filter
      (fun P => Char2Chowla.Part17a.mult F₁.1 P = 1) := by
    ext P
    simp only [Finset.mem_filter, S', Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hF₁0]
    constructor
    · rintro ⟨hP, hdvdM⟩
      have hm1 : Char2Chowla.Part17a.mult F₁.1 P = 1 :=
        (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mp hdvdM
      exact ⟨⟨hP, (Char2Chowla.Part17a.dvd_iff_mult_pos hP hF₁0).mpr (by omega)⟩, hm1⟩
    · rintro ⟨⟨hP, _⟩, hm1⟩
      exact ⟨hP, (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mpr hm1⟩
  have hMprod : M = ∏ P ∈ S', P := by
    rw [hS'eq]
    exact Char2Chowla.Part17a.sqfreePart_eq_prod_filter F₁.1
  have hS'prime : ∀ P ∈ S', Prime P := fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS'monic : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hS'prime P hP).ne_zero
  have hS'deg : ∀ P ∈ S', 1 ≤ P.natDegree := fun P hP => by
    have := Irreducible.natDegree_pos (hS'prime P hP).irreducible
    omega
  have hS'cop : ∀ P ∈ S', ∀ Q ∈ S', P ≠ Q → IsCoprime P Q := by
    intro P hP Q hQ hne
    have hP0 : P ≠ 0 := (hS'prime P hP).ne_zero
    have hQ0 : Q ≠ 0 := (hS'prime Q hQ).ne_zero
    have hrel : IsRelPrime P Q := by
      rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hP0]
      intro D hD1 hD2 hDprime
      have heq1 : D = P := Char2Chowla.Part17a.prime_dvd_prime_eq hDprime (hS'prime P hP) hD1
      have heq2 : D = Q := Char2Chowla.Part17a.prime_dvd_prime_eq hDprime (hS'prime Q hQ) hD2
      exact hne (heq1.symm.trans heq2)
    exact hrel.isCoprime
  obtain ⟨chiH, chiP, hHper, hHsup, hPall, hfacbox, hW⟩ := hfrob
  let φ : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => chiH A B * ∏ P ∈ S', chiP P A B
  have hterm : ∀ (a : Polynomial.degreeLT (ZMod 2) mA) (b : Polynomial.degreeLT (ZMod 2) mB),
      Char2Chowla.Part17d.boxTermAB h₀ F₁.1 (a.1 + Char2Chowla.Part17d.aShift m)
        (b.1 + Char2Chowla.Part17d.bShift m) =
      ((φ (a.1 + Char2Chowla.Part17d.aShift m) (b.1 + Char2Chowla.Part17d.bShift m) : ℤ) : ℝ) := by
    intro a b
    set F₀ : Char2Chowla.Part16.MonicDeg m :=
      (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).symm (a, b)
    have hF₀ : Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm F₀ = (a, b) :=
      (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).apply_symm_apply (a, b)
    have h1 : Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part17d.aShift m = a.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA ×
        Polynomial.degreeLT (ZMod 2) mB => q.1.1) hF₀
    have h2 : Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part17d.bShift m = b.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA ×
        Polynomial.degreeLT (ZMod 2) mB => q.2.1) hF₀
    have hA : a.1 + Char2Chowla.Part17d.aShift m = Char2Chowla.Part5.split0 F₀.1 := by
      rw [← h1, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    have hB : b.1 + Char2Chowla.Part17d.bShift m = Char2Chowla.Part5.split1 F₀.1 := by
      rw [← h2, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [hA, hB, ← Char2Chowla.Part17d.boxTerm_eq_boxTermAB m h₀ F₀ F₁]
    unfold Char2Chowla.Part16.boxTerm
    have hfac := hfacbox F₀
    dsimp only [φ]
    rw [hfac]
  set T : ℤ := ∑ a : Polynomial.degreeLT (ZMod 2) mA, ∑ b : Polynomial.degreeLT (ZMod 2) mB,
    φ (a.1 + Char2Chowla.Part17d.aShift m) (b.1 + Char2Chowla.Part17d.bShift m)
  have hT : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁) =
      (T : ℝ) := by
    rw [Char2Chowla.Part17d.sum_boxTerm_eq_sum_frobBox m hm h₀ F₁]
    dsimp only [T]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))
  have hφper : ∀ A B, φ A B = φ (A %ₘ F₁.1) (B %ₘ F₁.1) := by
    intro A B
    dsimp only [φ]
    have hdvdH : H ∣ F₁.1 := ⟨M, hfacF.trans (mul_comm M H)⟩
    have hH1 : chiH A B = chiH (A %ₘ F₁.1) (B %ₘ F₁.1) := by
      calc chiH A B = chiH (A %ₘ H) (B %ₘ H) := hHper A B
        _ = chiH ((A %ₘ F₁.1) %ₘ H) ((B %ₘ F₁.1) %ₘ H) := by
            have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := A)
            have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := B)
            rw [h1, h2]
        _ = chiH (A %ₘ F₁.1) (B %ₘ F₁.1) := (hHper (A %ₘ F₁.1) (B %ₘ F₁.1)).symm
    have hP1 : (∏ P ∈ S', chiP P A B) = ∏ P ∈ S', chiP P (A %ₘ F₁.1) (B %ₘ F₁.1) := by
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hdvdP : P ∣ F₁.1 := by
        have h1 : P ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
        exact dvd_trans h1 ⟨H, hfacF⟩
      calc chiP P A B = chiP P (A %ₘ P) (B %ₘ P) := (hPall P hP).1 A B
        _ = chiP P ((A %ₘ F₁.1) %ₘ P) ((B %ₘ F₁.1) %ₘ P) := by
            have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP
              (a := A)
            have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP
              (a := B)
            rw [h1, h2]
        _ = chiP P (A %ₘ F₁.1) (B %ₘ F₁.1) := ((hPall P hP).1 (A %ₘ F₁.1) (B %ₘ F₁.1)).symm
    rw [hH1, hP1]
  set R : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
    walsh2 F₁.1 φ v.1 w.1 *
      Char2Chowla.Part17d.resChar F₁.1 (v.1 * Char2Chowla.Part17d.aShift m) *
      Char2Chowla.Part17d.resChar F₁.1 (w.1 * Char2Chowla.Part17d.bShift m)
  have hinvZ : (2 : ℤ) ^ (2 * d) * T = (2 : ℤ) ^ (mA + mB) * R :=
    two_pow_mul_sum_frobBox_fourier hF₁monic hd1 φ hφper hmA (by omega : mB ≤ d)
      (Char2Chowla.Part17d.aShift m) (Char2Chowla.Part17d.bShift m)
  have hinv : (2 : ℝ) ^ (2 * d) * (T : ℝ) = (2 : ℝ) ^ (mA + mB) * (R : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hinvZ
    push_cast at h
    exact h
  have hwalsh : ∃ e : (ZMod 2)[X] → (ZMod 2)[X],
      (∀ P ∈ S', ∃ Q, (e P * Q) %ₘ P = 1) ∧
      ∀ v w : (ZMod 2)[X], |walsh2 F₁.1 φ v w| ≤
        (2 : ℤ) ^ (2 * H.natDegree) *
          ∏ P ∈ S', |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
    by_cases hH1' : 1 ≤ H.natDegree
    · have hHnotmem : H ∉ S' := by
        intro hmem
        have hPdvd : H ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hmem
        obtain ⟨c, hc⟩ := hPdvd
        obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
        change a₀ * M + b₀ * H = 1 at hab
        have hdvd1 : H ∣ a₀ * M + b₀ * H := ⟨a₀ * c + b₀, by rw [hc]; ring⟩
        rw [hab] at hdvd1
        have hHunit : IsUnit H := isUnit_of_dvd_one hdvd1
        obtain ⟨u, hu⟩ := hHunit
        have hu1 : (u : (ZMod 2)[X]) = 1 := by
          rw [Char2Chowla.Part17a.subsingleton_units_zmod2_poly.elim u 1]; rfl
        have hH11 : H = 1 := by rw [← hu, hu1]
        rw [hH11, Polynomial.natDegree_one] at hH1'
        omega
      let χ' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P => if P = H then chiH else chiP P
      have hmonic' : ∀ P ∈ insert H S', P.Monic := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hHmonic
        · exact hS'monic P hP'
      have hdeg' : ∀ P ∈ insert H S', 1 ≤ P.natDegree := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hH1'
        · exact hS'deg P hP'
      have hcop' : ∀ P ∈ insert H S', ∀ Q ∈ insert H S', P ≠ Q → IsCoprime P Q := by
        intro P hP Q hQ hne
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact absurd rfl hne
          · have hQdvdM : Q ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R) hQ'
            obtain ⟨c, hc⟩ := hQdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨b₀, a₀ * c, ?_⟩
            rw [hc] at hab
            linear_combination hab
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · have hPdvdM : P ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R) hP'
            obtain ⟨c, hc⟩ := hPdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨a₀ * c, b₀, ?_⟩
            rw [hc] at hab
            linear_combination hab
          · exact hS'cop P hP' Q hQ' hne
      have hper' : ∀ P ∈ insert H S', ∀ A B, χ' P A B = χ' P (A %ₘ P) (B %ₘ P) := by
        intro P hP A B
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · simp only [χ', ↓reduceIte]; exact hHper A B
        · have hne : P ≠ H := fun h => hHnotmem (h ▸ hP')
          simp only [χ', hne, ↓reduceIte]; exact (hPall P hP').1 A B
      have hprod' : ∏ P ∈ insert H S', P = F₁.1 := by
        rw [Finset.prod_insert hHnotmem, ← hMprod, hfacF, mul_comm]
      have hχ'prod : ∀ A B, ∏ P ∈ insert H S', χ' P A B = φ A B := by
        intro A B
        rw [Finset.prod_insert hHnotmem]
        dsimp only [χ', φ]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hne : P ≠ H := fun h => hHnotmem (h ▸ hP)
        simp only [hne, ↓reduceIte]
      obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization
        (insert H S') χ' hmonic' hdeg' hcop' hper'
      refine ⟨e, fun P hP => he P (Finset.mem_insert_of_mem hP), fun v w => ?_⟩
      have hcw : walsh2 F₁.1 φ v w = Char2Chowla.Part17e.crtWalsh (insert H S') χ' v w := by
        unfold walsh2 Char2Chowla.Part17e.crtWalsh
        have hdeg'2 : F₁.1.natDegree = (∏ P ∈ insert H S', P).natDegree :=
          congrArg Polynomial.natDegree hprod'.symm
        rw [hdeg'2, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [hχ'prod a.1 b.1]
        exact (congrArg (fun q : (ZMod 2)[X] =>
          φ a.1 b.1 * Char2Chowla.Part17d.resChar q (v * a.1) *
            Char2Chowla.Part17d.resChar q (w * b.1)) hprod').symm
      rw [hcw, hfac' v w, Finset.prod_insert hHnotmem, abs_mul, Finset.abs_prod]
      have hHbound : |Char2Chowla.Part17e.localWalsh H χ' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| ≤
          (2 : ℤ) ^ (2 * H.natDegree) := by
        have hsup' : ∀ A B, |χ' H A B| ≤ 1 := by
          intro A B
          simp only [χ', ↓reduceIte]
          exact hHsup A B
        exact abs_localWalsh_le_card_sq χ' hsup' ((v * e H) %ₘ H) ((w * e H) %ₘ H)
      have hS'eq' : (∏ P ∈ S',
          |Char2Chowla.Part17e.localWalsh P χ' ((v * e P) %ₘ P) ((w * e P) %ₘ P)|) =
          ∏ P ∈ S', |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hne : P ≠ H := fun h => hHnotmem (h ▸ hP)
        have hP'' : χ' P = chiP P := funext (fun X => funext (fun Y => by
          dsimp only [χ']
          simp only [hne, ↓reduceIte]))
        unfold Char2Chowla.Part17e.localWalsh
        rw [hP'']
      rw [hS'eq']
      exact mul_le_mul_of_nonneg_right hHbound (Finset.prod_nonneg (fun P _ => abs_nonneg _))
    · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
      set c₀ : ℤ := chiH 0 0
      have hφ1 : ∀ A B, φ A B = c₀ * ∏ P ∈ S', chiP P A B := by
        intro A B
        dsimp only [φ]
        have hH0' : chiH A B = c₀ := by
          have hHper' : chiH A B = chiH (A %ₘ H) (B %ₘ H) := hHper A B
          rw [hHper', hH11, Polynomial.modByMonic_one, Polynomial.modByMonic_one]
        rw [hH0']
      have hMeq : ∏ P ∈ S', P = F₁.1 := by rw [← hMprod, hfacF, hH11, mul_one]
      obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S' chiP
        hS'monic hS'deg hS'cop (fun P hP => (hPall P hP).1)
      refine ⟨e, he, fun v w => ?_⟩
      have hcw : walsh2 F₁.1 φ v w = c₀ * Char2Chowla.Part17e.crtWalsh S' chiP v w := by
        unfold walsh2 Char2Chowla.Part17e.crtWalsh
        have hMdeg : F₁.1.natDegree = (∏ P ∈ S', P).natDegree :=
          congrArg Polynomial.natDegree hMeq.symm
        rw [hMdeg, Finset.sum_comm]
        have h1 : (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              φ a.1 b.1 * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
            ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              c₀ * ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [hφ1 a.1 b.1]
          ring
        rw [h1]
        have h2 : (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
            c₀ * ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
            c₀ * ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1) := by
          have h2a : (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              c₀ * ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
              ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                  c₀ * ((∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                    Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) :=
            Finset.sum_congr rfl (fun a _ =>
              Finset.mul_sum Finset.univ
                (fun b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree =>
                  (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                    Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) c₀)
          have h2c : c₀ * (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
              ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                  c₀ * ((∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                    Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) :=
            (Finset.mul_sum Finset.univ
              (fun a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree =>
                ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                  (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                    Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) c₀).trans
              (Finset.sum_congr rfl (fun a _ =>
                Finset.mul_sum Finset.univ
                  (fun b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree =>
                    (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                      Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) c₀))
          exact h2a.trans h2c.symm
        rw [h2, hMeq]
      rw [hcw, hfac' v w, abs_mul, Finset.abs_prod]
      have hc₀ : |c₀| ≤ 1 := hHsup 0 0
      have hH0'' : (2 : ℤ) ^ (2 * H.natDegree) = 1 := by
        rw [hH11, Polynomial.natDegree_one]
        rfl
      rw [hH0'']
      calc |c₀| * ∏ P ∈ S',
            |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
          ≤ 1 * ∏ P ∈ S',
            |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| :=
            mul_le_mul_of_nonneg_right hc₀ (Finset.prod_nonneg (fun P _ => abs_nonneg _))
        _ = 1 * ∏ P ∈ S',
            |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := rfl
  obtain ⟨e, he, hwalsh⟩ := hwalsh
  let g : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P v w =>
    |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
  set Bad : Finset (ZMod 2)[X] := S'.filter (fun P => P ∣ h₀)
  set D₁ : Finset (ZMod 2)[X] := S'.filter (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y)
  set D₂ : Finset (ZMod 2)[X] := S'.filter (fun P => ¬ (P ∣ h₀) ∧ ¬ (P.natDegree ≤ y))
  set sumBad : ℕ := ∑ P ∈ Bad, P.natDegree
  set sumD₁ : ℕ := ∑ P ∈ D₁, P.natDegree
  set sumD₂ : ℕ := ∑ P ∈ D₂, P.natDegree
  have hS'split : S' = Bad ∪ (D₁ ∪ D₂) := by
    ext P
    simp only [Bad, D₁, D₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hP
      by_cases hp : P ∣ h₀
      · exact Or.inl ⟨hP, hp⟩
      · by_cases hq : P.natDegree ≤ y
        · exact Or.inr (Or.inl ⟨hP, hp, hq⟩)
        · exact Or.inr (Or.inr ⟨hP, hp, hq⟩)
    · rintro (⟨hP, _⟩ | ⟨hP, _, _⟩ | ⟨hP, _, _⟩) <;> exact hP
  have hdisj1 : Disjoint Bad (D₁ ∪ D₂) := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    simp only [Bad, D₁, D₂, Finset.mem_filter, Finset.mem_union] at hP1 hP2
    rcases hP2 with h2 | h2
    · exact h2.2.1 hP1.2
    · exact h2.2.1 hP1.2
  have hdisj2 : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    simp only [D₁, D₂, Finset.mem_filter] at hP1 hP2
    exact hP2.2.2 hP1.2.2
  have hsumS' : sumBad + sumD₁ + sumD₂ = ∑ P ∈ S', P.natDegree := by
    rw [hS'split, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    dsimp only [sumBad, sumD₁, sumD₂]
    ring
  have hsumM : ∑ P ∈ S', P.natDegree = M.natDegree := by
    have h1 : M.natDegree = (∏ P ∈ S', P).natDegree := congrArg Polynomial.natDegree hMprod
    rw [h1, Polynomial.natDegree_prod_of_monic S' (fun P => P) hS'monic]
  have hprod_bound : ∀ v w : (ZMod 2)[X], ∏ P ∈ S', g P v w ≤
      (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        ∏ P ∈ D₁, g P v w := by
    intro v w
    rw [prod_split_three S' (fun P => P ∣ h₀) (fun P => P.natDegree ≤ y) (fun P => g P v w)]
    have hBad : ∏ P ∈ Bad, g P v w ≤ (2 : ℤ) ^ (2 * sumBad) := by
      calc ∏ P ∈ Bad, g P v w ≤ ∏ P ∈ Bad, (2 : ℤ) ^ (2 * P.natDegree) :=
            Finset.prod_le_prod₀ (fun P _ => abs_nonneg _) (fun P hP => by
              show |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
                (2 : ℤ) ^ (2 * P.natDegree)
              exact abs_localWalsh_le_card_sq chiP ((hPall P (Finset.mem_filter.mp hP).1).2)
                ((v * e P) %ₘ P) ((w * e P) %ₘ P))
        _ = (2 : ℤ) ^ (∑ P ∈ Bad, 2 * P.natDegree) :=
            Finset.prod_pow_eq_pow_sum Bad (fun P => 2 * P.natDegree) 2
        _ = (2 : ℤ) ^ (2 * sumBad) := by rw [← Finset.mul_sum]
    have hD₂b : ∏ P ∈ D₂, g P v w ≤ (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) := by
      calc ∏ P ∈ D₂, g P v w ≤ ∏ P ∈ D₂, (4 * (2 : ℤ) ^ P.natDegree) :=
            Finset.prod_le_prod₀ (fun P _ => abs_nonneg _) (fun P hP => by
              obtain ⟨hP, hnot, _⟩ := Finset.mem_filter.mp hP
              have hb : LocalWalshBounds P chiP := hW P hP hnot
              show |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
                4 * (2 : ℤ) ^ P.natDegree
              exact abs_localWalsh_le_four (hS'monic P hP) (hS'deg P hP)
                (hS'prime P hP).irreducible chiP hb ((v * e P) %ₘ P) ((w * e P) %ₘ P))
        _ = (∏ _P ∈ D₂, (4 : ℤ)) * ∏ P ∈ D₂, (2 : ℤ) ^ P.natDegree := Finset.prod_mul_distrib
        _ = (4 : ℤ) ^ D₂.card * (2 : ℤ) ^ sumD₂ := by
            rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum D₂ (fun P => P.natDegree) 2]
    have h12 : (∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w) ≤
        (2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w) :=
      mul_le_mul_of_nonneg_right hBad (Finset.prod_nonneg (fun P _ => abs_nonneg _))
    have h123 : ((∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w)) * (∏ P ∈ D₂, g P v w) ≤
        ((2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w)) *
          ((4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)) :=
      mul_le_mul h12 hD₂b (Finset.prod_nonneg (fun P _ => abs_nonneg _))
        (mul_nonneg (by positivity) (Finset.prod_nonneg (fun P _ => abs_nonneg _)))
    calc ((∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w)) * (∏ P ∈ D₂, g P v w)
        ≤ ((2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w)) *
            ((4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)) := h123
      _ = (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            ∏ P ∈ D₁, g P v w := by ring
  have hδ₁ : (∏ P ∈ D₁, P).natDegree = sumD₁ := by
    rw [Polynomial.natDegree_prod_of_monic D₁ (fun P => P)
      (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
  have hδ₁nA : sumD₁ ≤ nA := by
    have hdvd : ∏ P ∈ D₁, P ∣ Char2Chowla.Part17a.smoothAllPart y F₁.1 := by
      unfold Char2Chowla.Part17a.smoothAllPart
      rw [Char2Chowla.Part17a.prod_primes_dvd_iff D₁
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1)]
      intro P hP
      obtain ⟨hP', _, hdeg⟩ := Finset.mem_filter.mp hP
      have hmem : P ∈ (Char2Chowla.Part17a.irredSupp F₁.1).filter
          (fun P => P.natDegree ≤ y) := by
        refine Finset.mem_filter.mpr ⟨?_, hdeg⟩
        rw [hS'eq] at hP'
        exact (Finset.mem_filter.mp hP').1
      exact Finset.dvd_prod_of_mem (fun Q => Q) hmem
    obtain ⟨Q, hQ⟩ := hdvd
    have hsm0 : Char2Chowla.Part17a.smoothAllPart y F₁.1 ≠ 0 := by
      unfold Char2Chowla.Part17a.smoothAllPart
      refine Finset.prod_ne_zero_iff.mpr (fun P hP =>
        (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
    have hD₁monic : (∏ P ∈ D₁, P).Monic :=
      monic_prod_of_monic D₁ (fun P => P) (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hsm0 hQ
    have hdegQ : (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree =
        (∏ P ∈ D₁, P).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hD₁monic.ne_zero hQ0]
    omega
  have hδ₁nB : sumD₁ ≤ nB := by omega
  have hfib : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
      ∏ P ∈ D₁, g P v.1 w.1) =
      (2 : ℤ) ^ (nA + nB - 2 * sumD₁) *
        ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
    have hnA' : (∏ P ∈ D₁, P).natDegree ≤ nA := by omega
    have hnB' : (∏ P ∈ D₁, P).natDegree ≤ nB := by omega
    have h := sum_prod_unit_modByMonic_two D₁
      (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
      (fun P hP => hS'deg P (Finset.mem_filter.mp hP).1)
      (fun P hP Q hQ hne => hS'cop P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hne)
      e (fun P hP => he P (Finset.mem_filter.mp hP).1) hnA' hnB'
      (fun P u t => |Char2Chowla.Part17e.localWalsh P chiP u t|)
    rw [hδ₁] at h
    exact h
  set K : ℤ := ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
    ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
      |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|
  have hK : (K : ℝ) ≤ (2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁) := by
    have h1 : (K : ℝ) ≤ ∏ P ∈ D₁, ((2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree)) := by
      have hcast : (K : ℝ) = ∏ P ∈ D₁,
          (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
              |((Char2Chowla.Part17e.localWalsh P chiP u.1 t.1 : ℤ) : ℝ)|) := by
        dsimp only [K]
        push_cast
        rfl
      rw [hcast]
      have hpt : ∀ P ∈ D₁, (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |((Char2Chowla.Part17e.localWalsh P chiP u.1 t.1 : ℤ) : ℝ)|) ≤
          (2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
        intro P hP
        obtain ⟨hP, hnot, _⟩ := Finset.mem_filter.mp hP
        have hb : LocalWalshBounds P chiP := hW P hP hnot
        exact sum_abs_localWalsh_le (hS'monic P hP) (hS'deg P hP) (hS'prime P hP).irreducible
          chiP hb
      refine Finset.prod_le_prod₀
        (fun P _ => Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _)))
        (fun P hP => hpt P hP)
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum D₁ (fun P => 3 * P.natDegree) 2] at h1
    have h2 : (∑ P ∈ D₁, 3 * P.natDegree) = 3 * sumD₁ := by rw [← Finset.mul_sum]
    rw [h2] at h1
    exact h1
  set W : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
    |walsh2 F₁.1 φ v.1 w.1|
  have hsumZ : W ≤ (2 : ℤ) ^ (2 * H.natDegree + 2 * sumBad + sumD₂ + (nA + nB - 2 * sumD₁)) *
      (4 : ℤ) ^ (D₂.card) * K := by
    have h1 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
        |walsh2 F₁.1 φ v.1 w.1|) ≤
        (2 : ℤ) ^ (2 * H.natDegree) *
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ S', g P v.1 w.1 := by
      have h1' : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          |walsh2 F₁.1 φ v.1 w.1|) ≤
          ∑ v : Polynomial.degreeLT (ZMod 2) nA,
            (2 : ℤ) ^ (2 * H.natDegree) * ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              ∏ P ∈ S', g P v.1 w.1 := by
        refine Finset.sum_le_sum (fun v _ => ?_)
        have hv : (∑ w : Polynomial.degreeLT (ZMod 2) nB, |walsh2 F₁.1 φ v.1 w.1|) ≤
            ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              (2 : ℤ) ^ (2 * H.natDegree) * ∏ P ∈ S', g P v.1 w.1 :=
          Finset.sum_le_sum (fun w _ => hwalsh v.1 w.1)
        have hv' : (∑ w : Polynomial.degreeLT (ZMod 2) nB,
              (2 : ℤ) ^ (2 * H.natDegree) * ∏ P ∈ S', g P v.1 w.1) =
            (2 : ℤ) ^ (2 * H.natDegree) * ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              ∏ P ∈ S', g P v.1 w.1 :=
          (Finset.mul_sum Finset.univ (fun w : Polynomial.degreeLT (ZMod 2) nB =>
            ∏ P ∈ S', g P v.1 w.1) ((2 : ℤ) ^ (2 * H.natDegree))).symm
        exact hv.trans (le_of_eq hv')
      have h1'' : (∑ v : Polynomial.degreeLT (ZMod 2) nA,
          (2 : ℤ) ^ (2 * H.natDegree) * ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ S', g P v.1 w.1) =
          (2 : ℤ) ^ (2 * H.natDegree) * ∑ v : Polynomial.degreeLT (ZMod 2) nA,
            ∑ w : Polynomial.degreeLT (ZMod 2) nB, ∏ P ∈ S', g P v.1 w.1 :=
        (Finset.mul_sum Finset.univ (fun v : Polynomial.degreeLT (ZMod 2) nA =>
          ∑ w : Polynomial.degreeLT (ZMod 2) nB, ∏ P ∈ S', g P v.1 w.1)
          ((2 : ℤ) ^ (2 * H.natDegree))).symm
      exact h1'.trans (le_of_eq h1'')
    have h2 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
        ∏ P ∈ S', g P v.1 w.1) ≤
        (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ D₁, g P v.1 w.1 := by
      set C : ℤ := (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)
      have h2' : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          ∏ P ∈ S', g P v.1 w.1) ≤
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            (C * ∏ P ∈ D₁, g P v.1 w.1) :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hprod_bound v.1 w.1))
      have h3 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          C * ∏ P ∈ D₁, g P v.1 w.1) =
          C * ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ D₁, g P v.1 w.1 := by
        have h3a : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            C * ∏ P ∈ D₁, g P v.1 w.1) =
            ∑ v : Polynomial.degreeLT (ZMod 2) nA,
              C * ∑ w : Polynomial.degreeLT (ZMod 2) nB, ∏ P ∈ D₁, g P v.1 w.1 :=
          Finset.sum_congr rfl (fun v _ =>
            (Finset.mul_sum Finset.univ (fun w : Polynomial.degreeLT (ZMod 2) nB =>
              ∏ P ∈ D₁, g P v.1 w.1) C).symm)
        exact h3a.trans ((Finset.mul_sum Finset.univ
          (fun v : Polynomial.degreeLT (ZMod 2) nA =>
            ∑ w : Polynomial.degreeLT (ZMod 2) nB, ∏ P ∈ D₁, g P v.1 w.1) C).symm)
      exact h2'.trans (le_of_eq h3)
    have h3 : (2 : ℤ) ^ (2 * H.natDegree) *
        (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          ∏ P ∈ S', g P v.1 w.1) ≤
        (2 : ℤ) ^ (2 * H.natDegree) *
          ((2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              ∏ P ∈ D₁, g P v.1 w.1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2 : ℤ) ^ (2 * H.natDegree) *
        ((2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ D₁, g P v.1 w.1) =
        (2 : ℤ) ^ (2 * H.natDegree + 2 * sumBad + sumD₂ + (nA + nB - 2 * sumD₁)) *
          (4 : ℤ) ^ (D₂.card) * K := by
      rw [hfib]
      dsimp only [K]
      have h5 : (2 : ℤ) ^ (2 * H.natDegree) *
          ((2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            ((2 : ℤ) ^ (nA + nB - 2 * sumD₁) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|)) =
          ((2 : ℤ) ^ (2 * H.natDegree) * (2 : ℤ) ^ (2 * sumBad) * (2 : ℤ) ^ (sumD₂) *
            (2 : ℤ) ^ (nA + nB - 2 * sumD₁)) * (4 : ℤ) ^ (D₂.card) *
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by ring
      rw [h5, ← pow_add, ← pow_add, ← pow_add]
    exact h1.trans (h3.trans (le_of_eq h4))
  have hsumR : (W : ℝ) ≤
      (2 : ℝ) ^ (2 * H.natDegree + 2 * sumBad + sumD₂ + (nA + nB - 2 * sumD₁)) *
        (4 : ℝ) ^ (D₂.card) * (K : ℝ) := by
    exact_mod_cast hsumZ
  have habsT : |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) / (2 : ℝ) ^ (2 * d) := by
    have h1 : (2 : ℝ) ^ (2 * d) * |(T : ℝ)| = (2 : ℝ) ^ (mA + mB) * |(R : ℝ)| := by
      have h := congrArg (abs : ℝ → ℝ) hinv
      rw [abs_mul, abs_mul] at h
      have hp1 : |(2 : ℝ) ^ (2 * d)| = (2 : ℝ) ^ (2 * d) := abs_of_pos (pow_pos (by norm_num) _)
      have hp2 : |(2 : ℝ) ^ (mA + mB)| = (2 : ℝ) ^ (mA + mB) :=
        abs_of_pos (pow_pos (by norm_num) _)
      rw [hp1, hp2] at h
      exact h
    have h2 : |(R : ℝ)| ≤ (W : ℝ) := by
      have h := abs_sum_walsh2_phase_le (M := F₁.1) (n₁ := nA) (n₂ := nB) φ
        (Char2Chowla.Part17d.aShift m) (Char2Chowla.Part17d.bShift m)
      dsimp only [R, W]
      rw [← Int.cast_abs]
      exact Int.cast_le.mpr h
    have h3 : (2 : ℝ) ^ (2 * d) * |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) := by
      calc (2 : ℝ) ^ (2 * d) * |(T : ℝ)| = (2 : ℝ) ^ (mA + mB) * |(R : ℝ)| := h1
        _ ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := pow_pos (by norm_num) _
    rw [le_div_iff₀ hpos]
    calc |(T : ℝ)| * (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (2 * d) * |(T : ℝ)| := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) := h3
  have hfinal : |(T : ℝ)| ≤
      (2 : ℝ) ^ (d + H.natDegree + sumBad) * (4 : ℝ) ^ (D₂.card) * (2 / 3 : ℝ) ^ (D₁.card) := by
    set E : ℕ := 2 * H.natDegree + 2 * sumBad + sumD₂ + (nA + nB - 2 * sumD₁)
    have hE : mA + mB + E + 3 * sumD₁ = 2 * d + (d + H.natDegree + sumBad) := by omega
    calc |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) / (2 : ℝ) ^ (2 * d) := habsT
      _ ≤ (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) * (K : ℝ)) /
            (2 : ℝ) ^ (2 * d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsumR (pow_nonneg (by norm_num) _))
            (pow_nonneg (by norm_num) _)
      _ ≤ (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) *
            ((2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁))) / (2 : ℝ) ^ (2 * d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hK (mul_nonneg (pow_nonneg (by norm_num) _)
                (pow_nonneg (by norm_num) _)))
              (pow_nonneg (by norm_num) _))
            (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (d + H.natDegree + sumBad) * (4 : ℝ) ^ (D₂.card) *
            (2 / 3 : ℝ) ^ (D₁.card) := by
          have h5 : (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) *
              ((2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁))) / (2 : ℝ) ^ (2 * d) =
              ((2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) / (2 : ℝ) ^ (2 * d)) *
                (4 : ℝ) ^ (D₂.card) * (2 / 3 : ℝ) ^ (D₁.card) := by ring
          rw [h5]
          have h6 : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) /
              (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (d + H.natDegree + sumBad) := by
            have h2d : (2 : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ (by norm_num)
            have hE' : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) =
                (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d + H.natDegree + sumBad) := by
              rw [← pow_add, ← pow_add, hE, pow_add]
            rw [hE']
            have h6a : (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d + H.natDegree + sumBad) / (2 : ℝ) ^ (2 * d) =
                (2 : ℝ) ^ (d + H.natDegree + sumBad) * (2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ (2 * d) := by
              rw [mul_comm ((2 : ℝ) ^ (2 * d)) ((2 : ℝ) ^ (d + H.natDegree + sumBad))]
            exact h6a.trans (mul_div_cancel_right₀ _ h2d)
          rw [h6]
  have hsumBad_le : sumBad ≤ h₀.natDegree := by
    set G₀ : (ZMod 2)[X] := ∏ P ∈ Bad, P
    have hG₀monic : G₀.Monic :=
      monic_prod_of_monic Bad (fun P => P) (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    have hdvd : G₀ ∣ h₀ := by
      rw [Char2Chowla.Part17a.prod_primes_dvd_iff Bad
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) h₀]
      intro P hP
      exact (Finset.mem_filter.mp hP).2
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hh₀ hQ
    have hdegQ : h₀.natDegree = G₀.natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hG₀monic.ne_zero hQ0]
    have hG₀deg : G₀.natDegree = sumBad := by
      rw [Polynomial.natDegree_prod_of_monic Bad (fun P => P)
        (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
    omega
  have hD₂card : D₂.card * (y + 1) ≤ sumD₂ := by
    have h1' : ∀ P ∈ D₂, y + 1 ≤ P.natDegree := fun P hP => by
      obtain ⟨_, _, hlt⟩ := Finset.mem_filter.mp hP
      omega
    calc D₂.card * (y + 1) = D₂.card • (y + 1) := (nsmul_eq_mul D₂.card (y + 1)).symm
      _ = ∑ _P ∈ D₂, (y + 1) := (Finset.sum_const (y + 1)).symm
      _ ≤ ∑ P ∈ D₂, P.natDegree := Finset.sum_le_sum h1'
  have hD₂div : D₂.card ≤ m / (y + 1) := by
    rw [Nat.le_div_iff_mul_le hy1]
    omega
  have hD₁card : D₁.card = Char2Chowla.Part17a.omegaSmoothGood y h₀ M := by
    have hD₁eq : D₁ = (Char2Chowla.Part17a.smoothPrimes y \
        Char2Chowla.Part17a.badPrimes y h₀).filter (fun P => P ∣ M) := by
      ext P
      simp only [D₁, Finset.mem_filter, S', Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
        Char2Chowla.Part17a.mem_smoothPrimes,
        Char2Chowla.Part17a.badPrimes, Finset.mem_sdiff,
        Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0]
      constructor
      · rintro ⟨⟨hP, hdvdM⟩, hnot, hdeg⟩
        exact ⟨⟨⟨hP.irreducible, hdeg⟩, fun h => hnot h.2⟩, hdvdM⟩
      · rintro ⟨⟨⟨hirr, hdeg⟩, hnot⟩, hdvdM⟩
        exact ⟨⟨Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mp hirr, hdvdM⟩,
          fun h => hnot ⟨⟨hirr, hdeg⟩, h⟩, hdeg⟩
    unfold Char2Chowla.Part17a.omegaSmoothGood
    rw [hD₁eq]
  rw [hT]
  calc |(T : ℝ)| ≤ (2 : ℝ) ^ (d + H.natDegree + sumBad) * (4 : ℝ) ^ (D₂.card) *
        (2 / 3 : ℝ) ^ (D₁.card) := hfinal
    _ ≤ (2 : ℝ) ^ (d + H.natDegree + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M) := by
        have hA : (2 : ℝ) ^ (d + H.natDegree + sumBad) ≤
            (2 : ℝ) ^ (d + H.natDegree + h₀.natDegree) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hB : (4 : ℝ) ^ (D₂.card) ≤ (4 : ℝ) ^ (m / (y + 1)) :=
          pow_le_pow_right₀ (by norm_num) hD₂div
        have hC : (2 / 3 : ℝ) ^ (D₁.card) =
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M) := by rw [hD₁card]
        rw [hC]
        exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) (le_refl _)
          (by positivity) (by positivity)

/-! ## 5. Region III with the cutoff `R` -/

open Classical in
/-- **Region III with the cutoff `R`.**  Instantiating `Part17d.region_III_real_bound` with
`α = log R / y`, `y = ⌊m / R⌋` and `49 m ≤ 100 (m / 2 - K)` (the exact form of `K ≤ m / 100`
needed to reach the `49 / 100` constant) gives the `Part16` `TIII` bound verbatim. -/
theorem region_III_real_bound_cutoff_R (h₀ : (ZMod 2)[X]) (m K hstar : ℕ) {R : ℝ} {y : ℕ}
    (hm : 3 ≤ m) (hR : 1 < R) (hy : y = ⌊(m : ℝ) / R⌋₊) (hy2 : 2 ≤ y)
    (hlogy : Real.log R ≤ (y : ℝ)) (hK : 49 * m ≤ 100 * (m / 2 - K)) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
              (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
              m / 2 - (m - F₁.1.natDegree) <
                (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ Real.exp (Real.exp 1) * (m : ℝ) *
          Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
  set α : ℝ := Real.log R / (y : ℝ)
  have hRpos : (0 : ℝ) < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hyR : (y : ℝ) ≤ (m : ℝ) / R := by
    rw [hy]
    exact Nat.floor_le (div_nonneg (Nat.cast_nonneg m) hRpos.le)
  have hα0 : 0 < α := div_pos hlogR (by positivity)
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one (by positivity)]
    exact hlogy
  have hKm : K ≤ m := by omega
  have hX : (49 / 100 : ℝ) * (m : ℝ) ≤ ((m / 2 - K : ℕ) : ℝ) := by
    have hcast : ((49 * m : ℕ) : ℝ) ≤ ((100 * (m / 2 - K) : ℕ) : ℝ) := by exact_mod_cast hK
    push_cast at hcast
    linarith
  have hRy : R * (y : ℝ) ≤ (m : ℝ) := by
    have h := (le_div_iff₀ hRpos).mp hyR
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h1 : R * Real.log R / (m : ℝ) ≤ α := by
    dsimp only [α]
    rw [div_le_div_iff₀ hmpos (by positivity)]
    have h2 : R * Real.log R * (y : ℝ) ≤ Real.log R * (m : ℝ) := by nlinarith [hRy, hlogR]
    linarith
  have hαX : (49 / 100 : ℝ) * R * Real.log R ≤ α * ((m / 2 - K : ℕ) : ℝ) := by
    have h2 : R * Real.log R / (m : ℝ) * ((m / 2 - K : ℕ) : ℝ) ≤
        α * ((m / 2 - K : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (49 / 100 : ℝ) * R * Real.log R ≤
        R * Real.log R / (m : ℝ) * ((m / 2 - K : ℕ) : ℝ) := by
      have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
      calc (49 / 100 : ℝ) * R * Real.log R
          = (49 / 100 : ℝ) * R * Real.log R * ((m : ℝ) * (m : ℝ)⁻¹) := by
              rw [mul_inv_cancel₀ hmne, mul_one]
        _ = (R * Real.log R / (m : ℝ)) * ((49 / 100 : ℝ) * (m : ℝ)) := by
              rw [div_eq_mul_inv]; ring
        _ ≤ (R * Real.log R / (m : ℝ)) * ((m / 2 - K : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hX (by positivity)
    exact h3.trans h2
  have hαy : α * (y : ℝ) = Real.log R := div_mul_cancel₀ (Real.log R) (by positivity)
  have hexp : Real.exp (-α * ((m / 2 - K : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) ≤
      Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
    rw [hαy, Real.exp_log hRpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hym : (y : ℝ) ≤ (m : ℝ) := by
    have h2 : (m : ℝ) / R ≤ (m : ℝ) := div_le_self (by positivity) hR.le
    linarith
  have hmain := Char2Chowla.Part17d.region_III_real_bound h₀ m K hstar y hy2 α hα0 hα1 hKm
  refine hmain.trans ?_
  calc Real.exp (Real.exp 1) * (y : ℝ) *
        Real.exp (-α * ((m / 2 - K : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
      ≤ Real.exp (Real.exp 1) * (m : ℝ) *
        Real.exp (-α * ((m / 2 - K : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hym (by positivity)) (by positivity)
    _ ≤ Real.exp (Real.exp 1) * (m : ℝ) *
        Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-! ## 6. Region IV: the real bound -/

open Classical in
/-- The Region IV stratum `w k h`: the `F₁` with `m - deg F₁ = k`, `deg (sqfullPart F₁) = h` and
`deg D^{sm}_y(F₁) ≤ (m - k) - (m + 1) / 2`. -/
noncomputable def regionIVStratum (m k h y : ℕ) : Finset (Polynomial.degreeLT (ZMod 2) m) :=
  Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
    F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
      (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h ∧
      (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤ (m - k) - (m + 1) / 2)

open Classical in
/-- **The Region IV stratum bound.**  Summing `region_IV_fiber_plancherel_bound` over the stratum
`w k h` and injecting `F₁ ↦ (sqfullPart F₁, sqfreePart F₁)` gives
`2 ^ (m - k + h + deg h₀) · 4 ^ (m / (y + 1)) · #sqfull(h) · 2 ^ (m - k - h) · (Main + Tail)`. -/
theorem region_IV_stratum_bound (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m k h y : ℕ}
    (hm : 1 ≤ m) (hy : 2 ≤ y) (hkh : k + h ≤ m) (hh0 : h + h₀.natDegree ≤ m / 2)
    (hmA : (m + 1) / 2 ≤ m - k)
    (hfrob : ∀ F₁ ∈ regionIVStratum m k h y,
      Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ F₁ ∈ regionIVStratum m k h y,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) := by
  set S : Finset (Polynomial.degreeLT (ZMod 2) m) := regionIVStratum m k h y
  set d₁ : ℕ := m - k - h
  set Sq : Finset (Char2Chowla.Part16.MonicDeg h) :=
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
      (fun H => Char2Chowla.Part17a.IsSquarefull H.1)
  set Sq' : Finset (ZMod 2)[X] := Sq.map ⟨Subtype.val, Subtype.val_injective⟩
  have hfib : ∀ F₁ ∈ S,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
        (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
            (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, hsm⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hd : F₁.1.natDegree = m - k := by omega
    have hb := region_IV_fiber_plancherel_bound h₀ hh₀ hm (by omega : 1 ≤ y) F₁ hF₁0
      (by omega : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree + h₀.natDegree ≤ m / 2)
      (by omega : (m + 1) / 2 ≤ F₁.1.natDegree)
      (by rw [hd]; exact hsm) (hfrob F₁ hF₁)
    rwa [hd, hh] at hb
  have h1 : (∑ F₁ ∈ S,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
          (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
    calc (∑ F₁ ∈ S,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ F₁ ∈ S, ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
              (Char2Chowla.Part17a.sqfreePart F₁.1))) := Finset.sum_le_sum hfib
      _ = (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
              (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
          rw [Finset.mul_sum]
  have hHsq : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (Char2Chowla.Part17a.sqfullPart F₁.1).Monic :=
    fun F₁ => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)
  have hMsq : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (Char2Chowla.Part17a.sqfreePart F₁.1).Monic :=
    fun F₁ => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
  have hdegF : ∀ F₁ ∈ S, F₁.1.natDegree = m - k := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, _, _⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    omega
  have hdegM : ∀ F₁ ∈ S,
      (Char2Chowla.Part17a.sqfreePart F₁.1).natDegree = d₁ := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, _⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hfac := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
    have hmul := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
      (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)] at hmul
    have hd := hdegF F₁ hF₁
    omega
  let g : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X] × (ZMod 2)[X] :=
    fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1, Char2Chowla.Part17a.sqfreePart F₁.1)
  have hmaps : ∀ F₁ ∈ S, g F₁ ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁ := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, _⟩ := (Finset.mem_filter.mp hF₁).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨⟨Char2Chowla.Part17a.sqfullPart F₁.1, hHsq F₁, hh⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Char2Chowla.Part17a.sqfullPart_isSquarefull F₁.1⟩
    · exact Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hMsq F₁, hdegM F₁ hF₁⟩
  have hinj : ∀ F₁ ∈ S, ∀ G ∈ S, g F₁ = g G → F₁ = G := by
    intro F₁ hF₁ G hG h
    obtain ⟨h1', h2'⟩ := Prod.mk.inj h
    have hF₁0 : F₁.1 ≠ 0 := (Finset.mem_filter.mp hF₁).2.1
    have hG0 : G.1 ≠ 0 := (Finset.mem_filter.mp hG).2.1
    apply Subtype.ext
    calc F₁.1 = Char2Chowla.Part17a.sqfreePart F₁.1 * Char2Chowla.Part17a.sqfullPart F₁.1 :=
          Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
      _ = Char2Chowla.Part17a.sqfreePart G.1 * Char2Chowla.Part17a.sqfullPart G.1 := by
          rw [h1', h2']
      _ = G.1 := (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hG0).symm
  have h2 : (∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
      (Char2Chowla.Part17a.sqfreePart F₁.1))) ≤
      ∑ p ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2) := by
    have himg : (∑ p ∈ S.image g, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2)) =
        ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
          (Char2Chowla.Part17a.sqfreePart F₁.1)) :=
      (Finset.sum_image (fun F₁ hF₁ G hG h => hinj F₁ hF₁ G hG h)).trans
        (Finset.sum_congr rfl (fun F₁ _ => rfl))
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr (fun F₁ hF₁ => hmaps F₁ hF₁))
      (fun p _ _ => by positivity)
  have h3 : (∑ p ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2)) =
      (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
    rw [Finset.sum_product]
    have hX : (∑ M₁ ∈ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁)) =
        ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
      rw [Char2Chowla.Part17a.monicFinset, Finset.sum_map]
      rfl
    have hY : (∑ x ∈ Sq', ∑ y_1 ∈ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (x, y_1).2)) =
        ∑ _x ∈ Sq', ∑ M₁ ∈ Char2Chowla.Part17a.monicFinset d₁,
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun M₁ _ => rfl))
    rw [hY, hX, Finset.sum_const, nsmul_eq_mul]
    have hcard : Sq'.card = Sq.card := Finset.card_map _
    rw [hcard]
  have h4 : (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) ≤
      (2 : ℝ) ^ d₁ *
        ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
          (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
          (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
        + Real.exp (Real.exp 1) * (y : ℝ) *
          Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
    have h := Char2Chowla.Part17a.smooth_factor_average_zmod2 hy h₀ hh₀ (c := (2 / 3 : ℝ))
      (by norm_num) (by norm_num) hα0 hα1 d₁
    have hpos : (0 : ℝ) < (2 : ℝ) ^ d₁ := by positivity
    have hne : (2 : ℝ) ^ d₁ ≠ 0 := hpos.ne'
    calc (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1))
        = (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) *
            ((2 : ℝ) ^ d₁ * (1 / (2 : ℝ) ^ d₁)) := by
          rw [mul_one_div_cancel hne, mul_one]
      _ = (2 : ℝ) ^ d₁ * ((1 / (2 : ℝ) ^ d₁) *
            ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
              (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) := by ring
      _ ≤ (2 : ℝ) ^ d₁ *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
  have h5 : (Sq.card : ℝ) ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2) :=
    Char2Chowla.Part17a.sqfull_monic_card_bound h
  have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have h6 : (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) ≤
      ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
        ((2 : ℝ) ^ d₁ *
          ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) :=
    mul_le_mul h5 h4 (Finset.sum_nonneg (fun M₁ _ => by positivity))
      (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity))
  calc (∑ F₁ ∈ S,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
            (Char2Chowla.Part17a.sqfreePart F₁.1)) := h1
    _ ≤ (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) :=
        mul_le_mul_of_nonneg_left (h2.trans (le_of_eq h3)) (by positivity)
    _ ≤ (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          (((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
            ((2 : ℝ) ^ d₁ *
              ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
                (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
                (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
              + Real.exp (Real.exp 1) * (y : ℝ) *
                Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))))) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) := by
        ring


open Classical in
/-- **The Region IV real bound.**  Summing `region_IV_stratum_bound` over `1 ≤ k ≤ K` and
`0 ≤ h ≤ h*` gives the `Part16` Region IV interface up to the explicit constants
`(1 - 2 ^ (-1/2))⁻¹ · 2 ^ (deg h₀)`. -/
theorem region_IV_real_bound (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m K hstar y : ℕ}
    (hm : 1 ≤ m) (hy : 2 ≤ y) (hK : K ≤ m / 2) (hhstar : hstar + h₀.natDegree ≤ m / 2)
    (hfrob : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      F₁.1 ≠ 0 → 1 ≤ m - F₁.1.natDegree → m - F₁.1.natDegree ≤ K →
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar →
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          F₁.1.natDegree - (m + 1) / 2 →
        Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ regionIVStratum m k h y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ *
            (2 : ℝ) ^ ((hstar : ℝ) / 2)) *
          ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
  set Main : ℝ := (2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
    (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
  set Tail₀ : ℝ := Real.exp (Real.exp 1) * (y : ℝ) *
    Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
  set A : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (4 : ℝ) ^ (m / (y + 1)) * (Main + Tail₀)
  have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hMain : 0 ≤ Main :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hpos1.le _))
      (Real.rpow_nonneg (by positivity) _)
  have hTail : 0 ≤ Tail₀ := by dsimp only [Tail₀]; positivity
  have hAnn : 0 ≤ A :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity)) (add_nonneg hMain hTail)
  have hstrat : ∀ k ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (hstar + 1),
      (∑ F₁ ∈ regionIVStratum m k h y,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
        A * ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
          (2 : ℝ) ^ (m - k - h)) := by
    intro k hk h hh
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hh1 : h ≤ hstar := by rw [Finset.mem_range] at hh; omega
    have hfib := region_IV_stratum_bound h₀ hh₀ hm hy (by omega : k + h ≤ m)
      (by omega : h + h₀.natDegree ≤ m / 2) (by omega : (m + 1) / 2 ≤ m - k)
      (fun F₁ hF₁ => by
        obtain ⟨hF₁0, hk', hh', hsm'⟩ := (Finset.mem_filter.mp hF₁).2
        have hlt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
        have ho1 : 1 ≤ m - F₁.1.natDegree := by omega
        have ho2 : m - F₁.1.natDegree ≤ K := by omega
        have ho3 : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar := by omega
        have hd' : F₁.1.natDegree = m - k := by omega
        have ho4 : (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
            F₁.1.natDegree - (m + 1) / 2 := by
          rw [hd']
          exact hsm'
        exact hfrob F₁ hF₁0 ho1 ho2 ho3 ho4)
      hα0 hα1
    have htail : Real.exp (Real.exp 1) * (y : ℝ) *
        Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) ≤ Tail₀ := by
      dsimp only [Tail₀]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have hsub : ((m - K - hstar : ℕ) : ℝ) ≤ ((m - k - h : ℕ) : ℝ) := by
        have h1 : m - K - hstar ≤ m - k - h := by omega
        exact_mod_cast h1
      nlinarith
    calc (∑ F₁ ∈ regionIVStratum m k h y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
            ((2 : ℝ) ^ (m - k - h) *
              (Main + Real.exp (Real.exp 1) * (y : ℝ) *
                Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) :=
          hfib
      _ ≤ (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
            ((2 : ℝ) ^ (m - k - h) * (Main + Tail₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add_right htail Main)
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m - k - h)))
            (mul_nonneg (mul_nonneg
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m - k + h + h₀.natDegree))
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (m / (y + 1))))
              (mul_nonneg (inv_nonneg.mpr hpos1.le)
                (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((h : ℝ) / 2))))
      _ = A * ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
            (2 : ℝ) ^ (m - k - h)) := by
          dsimp only [A]
          ring
  have hsum : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
      ∑ F₁ ∈ regionIVStratum m k h y,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      A * ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
          (2 : ℝ) ^ (m - k - h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h hh => hstrat k hk h hh)
  have hwt : ∀ k ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (hstar + 1),
      (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
        (2 : ℝ) ^ (m - k - h) =
      (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
        (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) := by
    intro k hk h hh
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hh1 : h ≤ hstar := by rw [Finset.mem_range] at hh; omega
    have ha : (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ (m - k - h) =
        (2 : ℝ) ^ (2 * m - 2 * k + h₀.natDegree) := by
      rw [← pow_add]
      congr 1
      omega
    have hb : (2 : ℝ) ^ (2 * m - 2 * k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) =
        (2 : ℝ) ^ (((2 * m - 2 * k + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hc : ((2 * m - 2 * k + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2 =
        ((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) + (h : ℝ) / 2) := by
      have hsub : ((2 * m - 2 * k + h₀.natDegree : ℕ) : ℝ) =
          ((2 * m : ℕ) : ℝ) - ((2 * k : ℕ) : ℝ) + (h₀.natDegree : ℝ) := by
        have hle : 2 * k ≤ 2 * m := by omega
        rw [Nat.cast_add, Nat.cast_sub hle]
      rw [hsub]
      push_cast
      ring
    have hd : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) +
        (-(2 * (k : ℝ)) + (h : ℝ) / 2)) =
        (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) *
          (2 : ℝ) ^ ((h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) + (h : ℝ) / 2)) := by
      simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    have he : (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
      rw [Real.rpow_natCast]
    have hf : (2 : ℝ) ^ ((h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) + (h : ℝ) / 2)) =
        (2 : ℝ) ^ (h₀.natDegree : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
          (2 : ℝ) ^ (m - k - h)
        = ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ (m - k - h)) *
            (2 : ℝ) ^ ((h : ℝ) / 2) := by ring
      _ = (2 : ℝ) ^ (2 * m - 2 * k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) := by rw [ha]
      _ = (2 : ℝ) ^ (((2 * m - 2 * k + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2) := hb
      _ = (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) +
            (-(2 * (k : ℝ)) + (h : ℝ) / 2)) := by rw [hc]
      _ = (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) *
            (2 : ℝ) ^ ((h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) + (h : ℝ) / 2)) := hd
      _ = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
            (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) := by rw [he, hf]; ring
  have hsum2 : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
      ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
        (2 : ℝ) ^ (m - k - h))) =
      (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) := by
    calc (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
              (2 : ℝ) ^ (m - k - h)))
        = ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
              (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2)) :=
          Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun h hh => hwt k hk h hh))
      _ = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
            ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
              (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
  have hw := Char2Chowla.Part16.region_IV_weight_bound (q := 2) (by norm_num) K hstar
    (R := 0) (A := 1) (by norm_num)
  have hw' : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
      (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ *
        (2 : ℝ) ^ ((hstar : ℝ) / 2) := by
    simpa [Real.rpow_zero] using hw
  have hne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  calc (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ regionIVStratum m k h y,
            |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * (A * ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            ((2 : ℝ) ^ (m - k + h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
              (2 : ℝ) ^ (m - k - h))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (2 : ℝ) ^ (2 * m)) * (A * ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2))) := by rw [hsum2]
    _ = (1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (2 * m) *
          (A * ((2 : ℝ) ^ (h₀.natDegree : ℝ) *
            ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
              (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2))) := by ring
    _ = A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            (2 : ℝ) ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) := by
        rw [one_div_mul_cancel hne, one_mul]
        ring
    _ ≤ A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ *
            (2 : ℝ) ^ ((hstar : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hw'
          (mul_nonneg hAnn (Real.rpow_nonneg (by norm_num) _))
    _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ *
            (2 : ℝ) ^ ((hstar : ℝ) / 2)) *
          ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
        dsimp only [A, Main, Tail₀]
        ring

end Char2Chowla.Part17g
