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

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 17e: the CRT product Walsh factorization

This module builds on `Part17d` (and does **not** import `Part17c`) against the shared 23-module
`.olean` cache, and closes the analytic step that Wave 96-B identified as the only remaining gap
towards the Region IV fibre Plancherel bound:

* §1 the CRT helpers for `degreeLT` and the `resInf` character (`Part17d.resChar`): reduction
  modulo a monic polynomial, divisibility from equal remainders, congruence invariance of the
  character, and the two-factor CRT splitting `resChar_crt_split` / `resChar_crt_split'`;
* §2 the two-factor CRT bijection `crtTwoEquiv` on `degreeLT` and the reindexing lemmas
  `sum_crt_two`, `sum_crt_two_double`, `sum_crt_two_double_factor`;
* §3 the **CRT product Walsh factorization** `crt_product_walsh_factorization`: for a finite set
  `S` of pairwise coprime monic polynomials of positive degree and a family `χ` of local factors
  periodic modulo their prime, the 2D Fourier transform of `∏ P ∈ S, χ P` over
  `degreeLT (deg ∏ P ∈ S, P)` factors into `∏ P ∈ S` of the local 2D Fourier transforms
  `localWalsh P χ` evaluated at the CRT frequency projections `(v * e P) %ₘ P`, for a family of
  Bézout cofactors `e P` that are units modulo `P`;
* §4 the `L¹` consequences: the CRT sum identity `sum_prod_crt`, the unit-multiplication
  reindexing `sum_mul_modByMonic_eq`, and the **`L¹` CRT factorization** `crt_walsh_l1_sum`
  (the `L¹` norm of the global 2D Fourier transform is the product of the local `L¹` norms).

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Char2Chowla.Part17e

open Polynomial Finset

/-! ## 1. CRT helpers for `degreeLT` and the `resInf` character -/

/-- Reduction modulo a monic polynomial lands in `degreeLT (deg M)` (also for `M = 1`). -/
theorem modByMonic_mem_degreeLT' {M : (ZMod 2)[X]} (hM : M.Monic) (N : (ZMod 2)[X]) :
    N %ₘ M ∈ Polynomial.degreeLT (ZMod 2) M.natDegree := by
  rw [Polynomial.mem_degreeLT]
  by_cases h1 : 1 ≤ M.natDegree
  · have hd : (N %ₘ M).natDegree < M.natDegree :=
      Polynomial.natDegree_modByMonic_lt N hM
        (Char2Chowla.Part11.ne_one_of_one_le_natDegree h1)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hd)
  · have hdeg0 : M.natDegree = 0 := by omega
    have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hdeg0
    rw [hM1, Polynomial.modByMonic_one, Polynomial.natDegree_one]
    exact WithBot.bot_lt_coe 0

/-- Equal remainders give a divisible difference. -/
theorem dvd_sub_of_modByMonic_eq {M a b : (ZMod 2)[X]} (h : a %ₘ M = b %ₘ M) : M ∣ a - b := by
  have ha := Polynomial.modByMonic_add_div a M
  have hb := Polynomial.modByMonic_add_div b M
  refine ⟨a /ₘ M - b /ₘ M, ?_⟩
  calc a - b = (a %ₘ M + M * (a /ₘ M)) - (b %ₘ M + M * (b /ₘ M)) := by rw [ha, hb]
    _ = M * (a /ₘ M - b /ₘ M) := by rw [h]; ring

/-- Reduction modulo a divisor agrees with reduction modulo the multiple. -/
theorem modByMonic_modByMonic_of_dvd {P M a : (ZMod 2)[X]} (hP : P.Monic)
    (hPM : P ∣ M) : (a %ₘ M) %ₘ P = a %ₘ P := by
  have ha := Polynomial.modByMonic_add_div a M
  have hb := Polynomial.modByMonic_add_div a P
  have hdvd : P ∣ a %ₘ M - a %ₘ P := by
    have hsub : a %ₘ M - a %ₘ P = P * (a /ₘ P) - M * (a /ₘ M) := by
      have h1 : a %ₘ M = a - M * (a /ₘ M) := by linear_combination ha
      have h2 : a %ₘ P = a - P * (a /ₘ P) := by linear_combination hb
      rw [h1, h2]; ring
    rw [hsub]
    exact dvd_sub (dvd_mul_right P _) (dvd_mul_of_dvd_left hPM _)
  have hx := Polynomial.modByMonic_add_div (a %ₘ M) P
  have hdvd2 : P ∣ (a %ₘ M) %ₘ P - a %ₘ P := by
    have hsub : (a %ₘ M) %ₘ P - a %ₘ P =
        (a %ₘ M - a %ₘ P) - P * ((a %ₘ M) /ₘ P) := by linear_combination hx
    rw [hsub]
    exact dvd_sub hdvd (dvd_mul_right P _)
  have hmem : (a %ₘ M) %ₘ P - a %ₘ P ∈ Polynomial.degreeLT (ZMod 2) P.natDegree :=
    sub_mem (modByMonic_mem_degreeLT' hP (a %ₘ M)) (modByMonic_mem_degreeLT' hP a)
  exact sub_eq_zero.mp (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hP hmem hdvd2)

/-- The `resInf` character only depends on the numerator modulo the denominator. -/
theorem resChar_eq_of_dvd_sub {M X Y : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (h : M ∣ X - Y) : Char2Chowla.Part17d.resChar M X = Char2Chowla.Part17d.resChar M Y := by
  unfold Char2Chowla.Part17d.resChar
  rw [Char2Chowla.Part17b.resInf_eq_of_dvd_sub hM h1 h]

theorem resChar_mod {M X : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree) :
    Char2Chowla.Part17d.resChar M X = Char2Chowla.Part17d.resChar M (X %ₘ M) := by
  refine resChar_eq_of_dvd_sub hM h1 ⟨X /ₘ M, ?_⟩
  have hx := Polynomial.modByMonic_add_div X M
  calc X - X %ₘ M = (X %ₘ M + M * (X /ₘ M)) - X %ₘ M := by rw [hx]
    _ = M * (X /ₘ M) := by ring

theorem resChar_mul_mod {M X Y : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree) :
    Char2Chowla.Part17d.resChar M (X * Y) =
      Char2Chowla.Part17d.resChar M (X %ₘ M * (Y %ₘ M)) := by
  refine resChar_eq_of_dvd_sub hM h1 ?_
  have hx := Polynomial.modByMonic_add_div X M
  have hy := Polynomial.modByMonic_add_div Y M
  have hXY : X * Y = (X %ₘ M + M * (X /ₘ M)) * (Y %ₘ M + M * (Y /ₘ M)) := by rw [hx, hy]
  refine ⟨X /ₘ M * (Y %ₘ M) + X %ₘ M * (Y /ₘ M) + M * (X /ₘ M) * (Y /ₘ M), ?_⟩
  calc X * Y - (X %ₘ M * (Y %ₘ M))
      = (X %ₘ M + M * (X /ₘ M)) * (Y %ₘ M + M * (Y /ₘ M)) - X %ₘ M * (Y %ₘ M) := by rw [hXY]
    _ = M * (X /ₘ M * (Y %ₘ M) + X %ₘ M * (Y /ₘ M) + M * (X /ₘ M) * (Y /ₘ M)) := by ring

/-- Every character modulo `1` is trivial. -/
theorem resChar_one (X : (ZMod 2)[X]) : Char2Chowla.Part17d.resChar 1 X = 1 := by
  unfold Char2Chowla.Part17d.resChar Char2Chowla.Part11.resInf
  simp [Char2Chowla.Part2.signZ2_zero]

/-- **Two-factor CRT splitting of the `resInf` character.** -/
theorem resChar_crt_split {M N e₀ e₁ X : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic)
    (h1M : 1 ≤ M.natDegree) (h1N : 1 ≤ N.natDegree) (hbez : e₀ * N + e₁ * M = 1) :
    Char2Chowla.Part17d.resChar (M * N) X =
      Char2Chowla.Part17d.resChar M (X * e₀) * Char2Chowla.Part17d.resChar N (X * e₁) := by
  unfold Char2Chowla.Part17d.resChar
  rw [Char2Chowla.Part17b.resInf_crt_split_two hM hN h1M h1N hbez,
    Char2Chowla.Part2.signZ2_add]

/-- The same splitting, allowing the second factor to be `1`. -/
theorem resChar_crt_split' {M N e₀ e₁ X : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic)
    (h1M : 1 ≤ M.natDegree) (hbez : e₀ * N + e₁ * M = 1) :
    Char2Chowla.Part17d.resChar (M * N) X =
      Char2Chowla.Part17d.resChar M (X * e₀) * Char2Chowla.Part17d.resChar N (X * e₁) := by
  by_cases h1N : 1 ≤ N.natDegree
  · exact resChar_crt_split hM hN h1M h1N hbez
  · have hN1 : N = 1 := Polynomial.eq_one_of_monic_natDegree_zero hN (by omega)
    rw [hN1, mul_one, resChar_one, mul_one]
    refine resChar_eq_of_dvd_sub hM h1M ⟨X * e₁, ?_⟩
    have hbez' : e₀ + e₁ * M = 1 := by
      have h0 := hbez
      rw [hN1, mul_one] at h0
      exact h0
    calc X - X * e₀ = X * (e₁ * M) := by linear_combination -X * hbez'
      _ = M * (X * e₁) := by ring

/-! ## 2. The two-factor CRT reindexing of `degreeLT` -/

/-- The CRT reduction map `a ↦ (a %ₘ M, a %ₘ N)` on `degreeLT (deg (M * N))`. -/
noncomputable def crtTwoMap {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic) :
    Polynomial.degreeLT (ZMod 2) (M * N).natDegree →
      Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree :=
  fun a => (⟨a.1 %ₘ M, modByMonic_mem_degreeLT' hM a.1⟩,
            ⟨a.1 %ₘ N, modByMonic_mem_degreeLT' hN a.1⟩)

theorem crtTwoMap_injective {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic)
    (hcop : IsCoprime M N) : Function.Injective (crtTwoMap hM hN) := by
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  have hM' : M ∣ a.1 - b.1 := dvd_sub_of_modByMonic_eq (congrArg Subtype.val h1)
  have hN' : N ∣ a.1 - b.1 := dvd_sub_of_modByMonic_eq (congrArg Subtype.val h2)
  obtain ⟨p, hp⟩ := hM'
  obtain ⟨q, hq⟩ := hN'
  have hNq : N ∣ M * p := by rw [← hp, hq]; exact dvd_mul_right N q
  obtain ⟨r, hr⟩ := hcop.symm.dvd_of_dvd_mul_left hNq
  have hMN : M * N ∣ a.1 - b.1 := ⟨r, by rw [hp, hr]; ring⟩
  have hmem : a.1 - b.1 ∈ Polynomial.degreeLT (ZMod 2) (M * N).natDegree := sub_mem a.2 b.2
  exact Subtype.ext
    (sub_eq_zero.mp (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT (hM.mul hN) hmem hMN))

theorem crtTwoMap_card {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic) :
    Fintype.card (Polynomial.degreeLT (ZMod 2) (M * N).natDegree) =
      Fintype.card (Polynomial.degreeLT (ZMod 2) M.natDegree ×
        Polynomial.degreeLT (ZMod 2) N.natDegree) := by
  rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
    Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2,
    hM.natDegree_mul hN, pow_add]

/-- **Two-factor CRT bijection on `degreeLT`.**  For coprime monic `M`, `N` the map
`a ↦ (a %ₘ M, a %ₘ N)` is a bijection `degreeLT (deg (M * N)) ≃ degreeLT (deg M) × degreeLT (deg N)`. -/
noncomputable def crtTwoEquiv {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic)
    (hcop : IsCoprime M N) :
    Polynomial.degreeLT (ZMod 2) (M * N).natDegree ≃
      Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree :=
  Equiv.ofBijective (crtTwoMap hM hN)
    ((Fintype.bijective_iff_injective_and_card (crtTwoMap hM hN)).mpr
      ⟨crtTwoMap_injective hM hN hcop, crtTwoMap_card hM hN⟩)

/-- **CRT reindexing of a `degreeLT` sum.** -/
theorem sum_crt_two {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic) (hcop : IsCoprime M N)
    {α : Type*} [AddCommMonoid α] (f : (ZMod 2)[X] → (ZMod 2)[X] → α) :
    (∑ a : Polynomial.degreeLT (ZMod 2) (M * N).natDegree, f (a.1 %ₘ M) (a.1 %ₘ N)) =
      ∑ p : Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree,
        f p.1.1 p.2.1 :=
  Fintype.sum_equiv (crtTwoEquiv hM hN hcop)
    (fun a => f (a.1 %ₘ M) (a.1 %ₘ N)) (fun p => f p.1.1 p.2.1) (fun _ => rfl)

/-- The same reindexing for a double sum. -/
theorem sum_crt_two_double {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic)
    (hcop : IsCoprime M N) {α : Type*} [AddCommMonoid α]
    (f : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → α) :
    (∑ a : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
      ∑ b : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
        f (a.1 %ₘ M) (a.1 %ₘ N) (b.1 %ₘ M) (b.1 %ₘ N)) =
      ∑ p : Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree,
        ∑ q : Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree,
          f p.1.1 p.2.1 q.1.1 q.2.1 := by
  have h1 : ∀ a : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
      (∑ b : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
        f (a.1 %ₘ M) (a.1 %ₘ N) (b.1 %ₘ M) (b.1 %ₘ N)) =
      ∑ q : Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree,
        f (a.1 %ₘ M) (a.1 %ₘ N) q.1.1 q.2.1 :=
    fun _ => sum_crt_two hM hN hcop (fun x y => f _ _ x y)
  simp_rw [h1]
  exact sum_crt_two hM hN hcop
    (fun x y => ∑ q : Polynomial.degreeLT (ZMod 2) M.natDegree ×
      Polynomial.degreeLT (ZMod 2) N.natDegree, f x y q.1.1 q.2.1)

/-- A product of two double sums. -/
theorem sum_prod_factor {A B : Type*} [Fintype A] [Fintype B] {α : Type*} [CommSemiring α]
    (g₁ : A → A → α) (g₂ : B → B → α) :
    (∑ p : A × B, ∑ q : A × B, g₁ p.1 q.1 * g₂ p.2 q.2) =
      (∑ a₀ : A, ∑ b₀ : A, g₁ a₀ b₀) * (∑ a₁ : B, ∑ b₁ : B, g₂ a₁ b₁) := by
  simp_rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]

/-- The unique element of `degreeLT 0` is `0`. -/
theorem sum_degreeLT_zero {α : Type*} [AddCommMonoid α] (f : (ZMod 2)[X] → α) :
    (∑ a : Polynomial.degreeLT (ZMod 2) 0, f a.1) = f 0 := by
  have hsub : Subsingleton (Polynomial.degreeLT (ZMod 2) 0) :=
    Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Char2Chowla.Part16.card_degreeLT_zmod2]; omega)
  rw [Finset.sum_eq_single (⟨0, by simp⟩ : Polynomial.degreeLT (ZMod 2) 0)]
  · intro b _ hb
    exact absurd (Subsingleton.elim b ⟨0, by simp⟩) hb
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-! ## 3. The CRT product Walsh factorization -/

theorem dvd_modByMonic_sub (M N : (ZMod 2)[X]) : M ∣ N %ₘ M - N := by
  refine ⟨-(N /ₘ M), ?_⟩
  linear_combination Polynomial.modByMonic_add_div N M

theorem resChar_mul_mod' {M X Y : (ZMod 2)[X]} (hM : M.Monic) :
    Char2Chowla.Part17d.resChar M (X * Y) =
      Char2Chowla.Part17d.resChar M (X %ₘ M * (Y %ₘ M)) := by
  by_cases h1 : 1 ≤ M.natDegree
  · exact resChar_mul_mod hM h1
  · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM (by omega)
    rw [hM1, resChar_one, resChar_one]

theorem modByMonic_mul_eq_one {P x y : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (hx : x %ₘ P = 1) (hy : y %ₘ P = 1) : (x * y) %ₘ P = 1 := by
  have hx1 : x = 1 + P * (x /ₘ P) := by rw [← hx, Polynomial.modByMonic_add_div x P]
  have hy1 : y = 1 + P * (y /ₘ P) := by rw [← hy, Polynomial.modByMonic_add_div y P]
  have hxy : x * y = (1 + P * (x /ₘ P)) * (1 + P * (y /ₘ P)) := by rw [← hx1, ← hy1]
  have hxy' : x * y = 1 + P * (x /ₘ P + y /ₘ P + P * (x /ₘ P) * (y /ₘ P)) := by
    rw [hxy]; ring
  have hzero : P ∣ P * (x /ₘ P + y /ₘ P + P * (x /ₘ P) * (y /ₘ P)) :=
    dvd_mul_right P _
  rw [hxy', add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr hzero, add_zero]
  exact Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hP
    (by rw [Polynomial.natDegree_one]; omega)

/-- A double `degreeLT 0` sum. -/
theorem sum_degreeLT_zero_double {α : Type*} [AddCommMonoid α]
    (f : (ZMod 2)[X] → (ZMod 2)[X] → α) :
    (∑ a : Polynomial.degreeLT (ZMod 2) 0, ∑ b : Polynomial.degreeLT (ZMod 2) 0, f a.1 b.1) =
      f 0 0 := by
  have h1 : (∑ a : Polynomial.degreeLT (ZMod 2) 0,
      ∑ b : Polynomial.degreeLT (ZMod 2) 0, f a.1 b.1) =
      ∑ a : Polynomial.degreeLT (ZMod 2) 0, f a.1 0 := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact sum_degreeLT_zero (fun y : (ZMod 2)[X] => f a.1 y)
  rw [h1]
  exact sum_degreeLT_zero (fun x : (ZMod 2)[X] => f x 0)

/-- CRT reindexing of a double sum that factors. -/
theorem sum_crt_two_double_factor {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic)
    (hcop : IsCoprime M N) {α : Type*} [CommSemiring α]
    (G₁ G₂ : (ZMod 2)[X] → (ZMod 2)[X] → α) :
    (∑ a : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
      ∑ b : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
        G₁ (a.1 %ₘ M) (b.1 %ₘ M) * G₂ (a.1 %ₘ N) (b.1 %ₘ N)) =
      (∑ a₀ : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ b₀ : Polynomial.degreeLT (ZMod 2) M.natDegree, G₁ a₀.1 b₀.1) *
      (∑ a₁ : Polynomial.degreeLT (ZMod 2) N.natDegree,
        ∑ b₁ : Polynomial.degreeLT (ZMod 2) N.natDegree, G₂ a₁.1 b₁.1) := by
  have h1 : (∑ a : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
      ∑ b : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
        G₁ (a.1 %ₘ M) (b.1 %ₘ M) * G₂ (a.1 %ₘ N) (b.1 %ₘ N)) =
      ∑ p : Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree,
        ∑ q : Polynomial.degreeLT (ZMod 2) M.natDegree × Polynomial.degreeLT (ZMod 2) N.natDegree,
          G₁ p.1.1 q.1.1 * G₂ p.2.1 q.2.1 := by
    refine Fintype.sum_equiv (crtTwoEquiv hM hN hcop)
      (fun a => ∑ b : Polynomial.degreeLT (ZMod 2) (M * N).natDegree,
        G₁ (a.1 %ₘ M) (b.1 %ₘ M) * G₂ (a.1 %ₘ N) (b.1 %ₘ N))
      (fun p => ∑ q : Polynomial.degreeLT (ZMod 2) M.natDegree ×
        Polynomial.degreeLT (ZMod 2) N.natDegree, G₁ p.1.1 q.1.1 * G₂ p.2.1 q.2.1)
      (fun a => ?_)
    exact sum_crt_two hM hN hcop (fun x y => G₁ (a.1 %ₘ M) x * G₂ (a.1 %ₘ N) y)
  rw [h1]
  exact sum_prod_factor
    (fun a₀ b₀ : Polynomial.degreeLT (ZMod 2) M.natDegree => G₁ a₀.1 b₀.1)
    (fun a₁ b₁ : Polynomial.degreeLT (ZMod 2) N.natDegree => G₂ a₁.1 b₁.1)

theorem dvd_sub_comm' {R : Type*} [CommRing R] {a b P : R} (h : P ∣ a - b) : P ∣ b - a := by
  obtain ⟨d, hd⟩ := h
  refine ⟨-d, ?_⟩
  have hneg : b - a = -(a - b) := by ring
  rw [hneg, hd]
  ring

/-- Congruent polynomials have equal remainders. -/
theorem modByMonic_eq_of_dvd_sub {P x y : (ZMod 2)[X]} (hP : P.Monic)
    (h : P ∣ x - y) : x %ₘ P = y %ₘ P := by
  have hx : P ∣ x - x %ₘ P :=
    dvd_sub_comm' (a := x %ₘ P) (b := x) (dvd_modByMonic_sub P x)
  have hy : P ∣ y - y %ₘ P :=
    dvd_sub_comm' (a := y %ₘ P) (b := y) (dvd_modByMonic_sub P y)
  have hdvd : P ∣ (x %ₘ P) - (y %ₘ P) := by
    have hsum : (x %ₘ P) - (y %ₘ P) = (x - y) - (x - x %ₘ P) + (y - y %ₘ P) := by ring
    rw [hsum]
    exact dvd_add (dvd_sub h hx) hy
  have hmem : (x %ₘ P) - (y %ₘ P) ∈ Polynomial.degreeLT (ZMod 2) P.natDegree :=
    sub_mem (modByMonic_mem_degreeLT' hP x) (modByMonic_mem_degreeLT' hP y)
  exact sub_eq_zero.mp (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hP hmem hdvd)

theorem modByMonic_mul_left {P a b : (ZMod 2)[X]} (hP : P.Monic) :
    ((a %ₘ P) * b) %ₘ P = (a * b) %ₘ P := by
  refine modByMonic_eq_of_dvd_sub hP ⟨-(a /ₘ P) * b, ?_⟩
  have ha : a %ₘ P = a - P * (a /ₘ P) := by
    linear_combination Polynomial.modByMonic_add_div a P
  calc (a %ₘ P) * b - a * b = (a %ₘ P - a) * b := by ring
    _ = -(P * (a /ₘ P)) * b := by rw [ha]; ring
    _ = P * (-(a /ₘ P) * b) := by ring

theorem modByMonic_mul_right {P a b : (ZMod 2)[X]} (hP : P.Monic) :
    (a * (b %ₘ P)) %ₘ P = (a * b) %ₘ P := by
  refine modByMonic_eq_of_dvd_sub hP ⟨-(b /ₘ P) * a, ?_⟩
  have hb : b %ₘ P = b - P * (b /ₘ P) := by
    linear_combination Polynomial.modByMonic_add_div b P
  calc a * (b %ₘ P) - a * b = a * (b %ₘ P - b) := by ring
    _ = a * (-(P * (b /ₘ P))) := by rw [hb]; ring
    _ = P * (-(b /ₘ P) * a) := by ring

/-- Reduction modulo `P` of a product only depends on the first factor modulo a multiple of `P`. -/
theorem mul_modByMonic_of_dvd {P M : (ZMod 2)[X]} (hP : P.Monic) (hPM : P ∣ M)
    (v e : (ZMod 2)[X]) : (v * e) %ₘ P = ((v %ₘ M) * e) %ₘ P := by
  have hdvdM : M ∣ v - v %ₘ M :=
    dvd_sub_comm' (a := v %ₘ M) (b := v) (dvd_modByMonic_sub M v)
  have hdvd : P ∣ v * e - (v %ₘ M) * e := by
    have hsub : v * e - (v %ₘ M) * e = (v - v %ₘ M) * e := by ring
    rw [hsub]
    exact dvd_mul_of_dvd_left (dvd_trans hPM hdvdM) e
  exact modByMonic_eq_of_dvd_sub hP hdvd

/-- A polynomial in `degreeLT (deg M)` has `natDegree < deg M` when `deg M ≥ 1`. -/
theorem natDegree_lt_of_mem_degreeLT' {M p : (ZMod 2)[X]} (h1 : 1 ≤ M.natDegree)
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) M.natDegree) : p.natDegree < M.natDegree := by
  by_cases hp0 : p = 0
  · rw [hp0, Polynomial.natDegree_zero]; omega
  · have hd : p.degree < (M.natDegree : WithBot ℕ) := Polynomial.mem_degreeLT.mp hp
    rw [Polynomial.degree_eq_natDegree hp0] at hd
    exact WithBot.coe_lt_coe.mp hd

theorem dvd_sub_one_of_modByMonic_eq_one {P x : (ZMod 2)[X]} (hP : P.Monic)
    (h1 : 1 ≤ P.natDegree) (hx : x %ₘ P = 1) : P ∣ x - 1 := by
  have h1' : (1 : (ZMod 2)[X]) %ₘ P = 1 :=
    Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hP
      (by rw [Polynomial.natDegree_one]; omega)
  exact dvd_sub_of_modByMonic_eq (hx.trans h1'.symm)

/-- A sum over a product type of a product factors. -/
theorem sum_prod_type_mul {A B : Type*} [Fintype A] [Fintype B] {α : Type*} [CommSemiring α]
    (g : A → α) (h : B → α) :
    (∑ p : A × B, g p.1 * h p.2) = (∑ a : A, g a) * (∑ b : B, h b) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Multiplication by a unit modulo `P` permutes `degreeLT (deg P)`. -/
theorem sum_mul_modByMonic_eq {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    {e Q : (ZMod 2)[X]} (hQ : (e * Q) %ₘ P = 1)
    {α : Type*} [AddCommMonoid α] (f : (ZMod 2)[X] → α) :
    (∑ x : Polynomial.degreeLT (ZMod 2) P.natDegree, f ((x.1 * e) %ₘ P)) =
      ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, f u.1 := by
  let φ : Polynomial.degreeLT (ZMod 2) P.natDegree →
      Polynomial.degreeLT (ZMod 2) P.natDegree :=
    fun x => ⟨(x.1 * e) %ₘ P, modByMonic_mem_degreeLT' hP _⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h : (x.1 * e) %ₘ P = (y.1 * e) %ₘ P := congrArg Subtype.val hxy
    have hx1 : (x.1 * (e * Q)) %ₘ P = x.1 := by
      have hdvd : P ∣ x.1 * (e * Q) - x.1 := by
        have hsub : x.1 * (e * Q) - x.1 = x.1 * (e * Q - 1) := by ring
        rw [hsub]
        exact dvd_mul_of_dvd_right (dvd_sub_one_of_modByMonic_eq_one hP h1 hQ) x.1
      rw [modByMonic_eq_of_dvd_sub hP hdvd]
      exact Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hP
        (natDegree_lt_of_mem_degreeLT' h1 x.2)
    have hy1 : (y.1 * (e * Q)) %ₘ P = y.1 := by
      have hdvd : P ∣ y.1 * (e * Q) - y.1 := by
        have hsub : y.1 * (e * Q) - y.1 = y.1 * (e * Q - 1) := by ring
        rw [hsub]
        exact dvd_mul_of_dvd_right (dvd_sub_one_of_modByMonic_eq_one hP h1 hQ) y.1
      rw [modByMonic_eq_of_dvd_sub hP hdvd]
      exact Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hP
        (natDegree_lt_of_mem_degreeLT' h1 y.2)
    have h2 : (x.1 * (e * Q)) %ₘ P = (y.1 * (e * Q)) %ₘ P := by
      have hdvd : P ∣ x.1 * (e * Q) - y.1 * (e * Q) := by
        have hsub : x.1 * (e * Q) - y.1 * (e * Q) = ((x.1 * e) - (y.1 * e)) * Q := by ring
        rw [hsub]
        exact dvd_mul_of_dvd_left (dvd_sub_of_modByMonic_eq h) Q
      exact modByMonic_eq_of_dvd_sub hP hdvd
    exact Subtype.ext (hx1.symm.trans (h2.trans hy1))
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, rfl⟩
  exact Fintype.sum_equiv (Equiv.ofBijective φ hbij)
    (fun x => f ((x.1 * e) %ₘ P)) (fun u => f u.1) (fun _ => rfl)

/-- The CRT reindexing of a factored sum. -/
theorem sum_crt_two_factor {M N : (ZMod 2)[X]} (hM : M.Monic) (hN : N.Monic)
    (hcop : IsCoprime M N) {α : Type*} [CommSemiring α]
    (G₁ G₂ : (ZMod 2)[X] → α) :
    (∑ v : Polynomial.degreeLT (ZMod 2) (M * N).natDegree, G₁ (v.1 %ₘ M) * G₂ (v.1 %ₘ N)) =
      (∑ x : Polynomial.degreeLT (ZMod 2) M.natDegree, G₁ x.1) *
      (∑ y : Polynomial.degreeLT (ZMod 2) N.natDegree, G₂ y.1) := by
  rw [sum_crt_two hM hN hcop (fun x y => G₁ x * G₂ y)]
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.sum_mul_sum]

/-- **The CRT sum identity.**  For any family of units `e P` modulo `P`, the sum over
`degreeLT (deg ∏ P ∈ S, P)` of a product of local functions factors into the product of the local
sums. -/
theorem sum_prod_crt (S : Finset (ZMod 2)[X])
    (hmonic : ∀ P ∈ S, P.Monic) (hdeg : ∀ P ∈ S, 1 ≤ P.natDegree)
    (hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q)
    (f : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (e : (ZMod 2)[X] → (ZMod 2)[X]) (he : ∀ P ∈ S, ∃ Q, (e P * Q) %ₘ P = 1) :
    (∑ v : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
      ∏ P ∈ S, f P ((v.1 * e P) %ₘ P)) =
      ∏ P ∈ S, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, f P u.1 := by
  induction S using Finset.induction with
  | empty =>
    have h1 : (∏ P ∈ (∅ : Finset (ZMod 2)[X]), P) = 1 := Finset.prod_empty
    rw [h1, Polynomial.natDegree_one]
    simp only [Finset.prod_empty]
    rw [sum_degreeLT_zero (fun _ : (ZMod 2)[X] => (1 : ℤ))]
  | insert P₀ S' hP₀ ih =>
    have hmonic' : ∀ P ∈ S', P.Monic := fun P hP => hmonic P (Finset.mem_insert_of_mem hP)
    have hdeg' : ∀ P ∈ S', 1 ≤ P.natDegree := fun P hP => hdeg P (Finset.mem_insert_of_mem hP)
    have hcop' : ∀ P ∈ S', ∀ Q ∈ S', P ≠ Q → IsCoprime P Q :=
      fun P hP Q hQ hne =>
        hcop P (Finset.mem_insert_of_mem hP) Q (Finset.mem_insert_of_mem hQ) hne
    have he' : ∀ P ∈ S', ∃ Q, (e P * Q) %ₘ P = 1 :=
      fun P hP => he P (Finset.mem_insert_of_mem hP)
    have hih := ih hmonic' hdeg' hcop' he'
    have hL'monic : (∏ P ∈ S', P).Monic := monic_prod_of_monic S' (fun P => P) hmonic'
    have hP₀monic : P₀.Monic := hmonic P₀ (Finset.mem_insert_self P₀ S')
    have hP₀deg : 1 ≤ P₀.natDegree := hdeg P₀ (Finset.mem_insert_self P₀ S')
    have hcopP₀L' : IsCoprime P₀ (∏ P ∈ S', P) :=
      IsCoprime.prod_right (s := fun Q => Q) (t := S') (fun Q hQ =>
        hcop P₀ (Finset.mem_insert_self P₀ S') Q (Finset.mem_insert_of_mem hQ)
          (fun h => hP₀ (h ▸ hQ)))
    have hpt : ∀ v : (ZMod 2)[X],
        (∏ P ∈ insert P₀ S', f P ((v * e P) %ₘ P)) =
          f P₀ (((v %ₘ P₀) * e P₀) %ₘ P₀) *
            ∏ P ∈ S', f P (((v %ₘ ∏ Q ∈ S', Q) * e P) %ₘ P) := by
      intro v
      rw [Finset.prod_insert hP₀]
      have h0 : (v * e P₀) %ₘ P₀ = ((v %ₘ P₀) * e P₀) %ₘ P₀ :=
        (modByMonic_mul_left hP₀monic (a := v) (b := e P₀)).symm
      have h1 : (∏ P ∈ S', f P ((v * e P) %ₘ P)) =
          ∏ P ∈ S', f P (((v %ₘ ∏ Q ∈ S', Q) * e P) %ₘ P) :=
        Finset.prod_congr rfl (fun P hP => congrArg (f P)
          (mul_modByMonic_of_dvd (hmonic' P hP) (Finset.dvd_prod_of_mem (fun Q => Q) hP) v (e P)))
      rw [h0, h1]
    have hL : ∏ P ∈ insert P₀ S', P = P₀ * ∏ P ∈ S', P := Finset.prod_insert hP₀
    have hsum : (∑ v : Polynomial.degreeLT (ZMod 2) (∏ P ∈ insert P₀ S', P).natDegree,
        ∏ P ∈ insert P₀ S', f P ((v.1 * e P) %ₘ P)) =
        (∑ x : Polynomial.degreeLT (ZMod 2) P₀.natDegree, f P₀ ((x.1 * e P₀) %ₘ P₀)) *
        (∑ y : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
          ∏ P ∈ S', f P ((y.1 * e P) %ₘ P)) := by
      rw [hL]
      have h1 : (∑ v : Polynomial.degreeLT (ZMod 2) (P₀ * ∏ P ∈ S', P).natDegree,
          ∏ P ∈ insert P₀ S', f P ((v.1 * e P) %ₘ P)) =
          ∑ v : Polynomial.degreeLT (ZMod 2) (P₀ * ∏ P ∈ S', P).natDegree,
            f P₀ (((v.1 %ₘ P₀) * e P₀) %ₘ P₀) *
              ∏ P ∈ S', f P (((v.1 %ₘ ∏ Q ∈ S', Q) * e P) %ₘ P) :=
        Finset.sum_congr rfl (fun v _ => hpt v.1)
      rw [h1]
      exact sum_crt_two_factor hP₀monic hL'monic hcopP₀L'
        (fun x => f P₀ ((x * e P₀) %ₘ P₀)) (fun y => ∏ P ∈ S', f P ((y * e P) %ₘ P))
    rw [hsum]
    obtain ⟨Q, hQ⟩ := he P₀ (Finset.mem_insert_self P₀ S')
    have hfirst : (∑ x : Polynomial.degreeLT (ZMod 2) P₀.natDegree,
        f P₀ ((x.1 * e P₀) %ₘ P₀)) =
        ∑ u : Polynomial.degreeLT (ZMod 2) P₀.natDegree, f P₀ u.1 :=
      sum_mul_modByMonic_eq hP₀monic hP₀deg hQ (fun y => f P₀ y)
    rw [hfirst, hih, Finset.prod_insert hP₀]

/-- The 2D Fourier transform of the product of the local factors over the squarefree modulus
`∏ P ∈ S, P`. -/
noncomputable def crtWalsh (S : Finset (ZMod 2)[X])
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (v w : (ZMod 2)[X]) : ℤ :=
  ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
    ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
      (∏ P ∈ S, χ P a.1 b.1) * Char2Chowla.Part17d.resChar (∏ P ∈ S, P) (v * a.1) *
        Char2Chowla.Part17d.resChar (∏ P ∈ S, P) (w * b.1)

/-- The local 2D Fourier transform at the prime `P`. -/
noncomputable def localWalsh (P : (ZMod 2)[X])
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (u t : (ZMod 2)[X]) : ℤ :=
  ∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
    ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
      χ P a.1 b.1 * Char2Chowla.Part17d.resChar P (u * a.1) *
        Char2Chowla.Part17d.resChar P (t * b.1)

theorem localWalsh_congr {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    {u u' t t' : (ZMod 2)[X]} (hu : P ∣ u - u') (ht : P ∣ t - t') :
    localWalsh P χ u t = localWalsh P χ u' t' := by
  unfold localWalsh
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  have h1' : Char2Chowla.Part17d.resChar P (u * a.1) =
      Char2Chowla.Part17d.resChar P (u' * a.1) := by
    refine resChar_eq_of_dvd_sub hP h1 ?_
    have hsub : u * a.1 - u' * a.1 = (u - u') * a.1 := by ring
    rw [hsub]; exact dvd_mul_of_dvd_left hu _
  have h2' : Char2Chowla.Part17d.resChar P (t * b.1) =
      Char2Chowla.Part17d.resChar P (t' * b.1) := by
    refine resChar_eq_of_dvd_sub hP h1 ?_
    have hsub : t * b.1 - t' * b.1 = (t - t') * b.1 := by ring
    rw [hsub]; exact dvd_mul_of_dvd_left ht _
  rw [h1', h2']

/-- **The CRT product Walsh factorization.**  For a finite set `S` of pairwise coprime monic
polynomials of positive degree and a family `χ` of local factors that are periodic modulo their
prime, the 2D Fourier transform of `∏ P ∈ S, χ P` over `degreeLT (deg ∏ P ∈ S, P)` factors into
the product of the local 2D Fourier transforms, evaluated at the CRT frequency projections
`(v * e P) %ₘ P` for a family of Bézout cofactors `e P` that are units modulo `P`. -/
theorem crt_product_walsh_factorization
    (S : Finset (ZMod 2)[X])
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hmonic : ∀ P ∈ S, P.Monic) (hdeg : ∀ P ∈ S, 1 ≤ P.natDegree)
    (hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q)
    (hper : ∀ P ∈ S, ∀ A B, χ P A B = χ P (A %ₘ P) (B %ₘ P)) :
    ∃ e : (ZMod 2)[X] → (ZMod 2)[X],
      (∀ P ∈ S, ∃ Q, (e P * Q) %ₘ P = 1) ∧
      ∀ v w : (ZMod 2)[X],
        crtWalsh S χ v w =
          ∏ P ∈ S, localWalsh P χ ((v * e P) %ₘ P) ((w * e P) %ₘ P) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨fun _ => 1, by simp, ?_⟩
    intro v w
    unfold crtWalsh
    have h1 : (∏ P ∈ (∅ : Finset (ZMod 2)[X]), P) = 1 := Finset.prod_empty
    rw [h1, Polynomial.natDegree_one]
    simp only [Finset.prod_empty, one_mul, resChar_one]
    rw [sum_degreeLT_zero_double (fun _ _ => (1 : ℤ))]
  | insert P₀ S' hP₀ ih =>
    have hmonic' : ∀ P ∈ S', P.Monic := fun P hP => hmonic P (Finset.mem_insert_of_mem hP)
    have hdeg' : ∀ P ∈ S', 1 ≤ P.natDegree := fun P hP => hdeg P (Finset.mem_insert_of_mem hP)
    have hcop' : ∀ P ∈ S', ∀ Q ∈ S', P ≠ Q → IsCoprime P Q :=
      fun P hP Q hQ hne =>
        hcop P (Finset.mem_insert_of_mem hP) Q (Finset.mem_insert_of_mem hQ) hne
    have hper' : ∀ P ∈ S', ∀ A B, χ P A B = χ P (A %ₘ P) (B %ₘ P) :=
      fun P hP => hper P (Finset.mem_insert_of_mem hP)
    obtain ⟨e', he'unit, he'fac⟩ := ih hmonic' hdeg' hcop' hper'
    set L' : (ZMod 2)[X] := ∏ P ∈ S', P
    have hL'monic : L'.Monic := monic_prod_of_monic S' (fun P => P) hmonic'
    have hP₀monic : P₀.Monic := hmonic P₀ (Finset.mem_insert_self P₀ S')
    have hP₀deg : 1 ≤ P₀.natDegree := hdeg P₀ (Finset.mem_insert_self P₀ S')
    have hcopP₀L' : IsCoprime P₀ L' :=
      IsCoprime.prod_right (s := fun Q => Q) (t := S') (fun Q hQ =>
        hcop P₀ (Finset.mem_insert_self P₀ S') Q (Finset.mem_insert_of_mem hQ)
          (fun h => hP₀ (h ▸ hQ)))
    have hbez_ex : ∃ c₀ c₁ : (ZMod 2)[X], c₀ * P₀ + c₁ * L' = 1 := hcopP₀L'
    obtain ⟨c₀, c₁, hbez0⟩ := hbez_ex
    set e₀ : (ZMod 2)[X] := c₁
    set e₁ : (ZMod 2)[X] := c₀
    have hbez : e₀ * L' + e₁ * P₀ = 1 := by linear_combination hbez0
    have h1modP₀ : (1 : (ZMod 2)[X]) %ₘ P₀ = 1 :=
      Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hP₀monic
        (by rw [Polynomial.natDegree_one]; omega)
    have he₀unit : ∃ Q, (e₀ * Q) %ₘ P₀ = 1 := by
      refine ⟨L', ?_⟩
      have hbezL : e₀ * L' = 1 - e₁ * P₀ := by linear_combination hbez
      have hdvd : P₀ ∣ e₁ * P₀ := ⟨e₁, by ring⟩
      rw [hbezL, sub_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hP₀monic).mpr hdvd,
        sub_zero, h1modP₀]
    have he₁unit : ∀ P ∈ S', ∃ Q, (e₁ * Q) %ₘ P = 1 := by
      intro P hP
      have hPmonic : P.Monic := hmonic' P hP
      have hPdeg : 1 ≤ P.natDegree := hdeg' P hP
      obtain ⟨c, hc⟩ : P ∣ L' := Finset.dvd_prod_of_mem (fun Q => Q) hP
      refine ⟨P₀, ?_⟩
      have hbezP : e₁ * P₀ = 1 - e₀ * L' := by linear_combination hbez
      have hdvd : P ∣ e₀ * L' := ⟨e₀ * c, by rw [hc]; ring⟩
      rw [hbezP, sub_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hPmonic).mpr hdvd,
        sub_zero]
      exact Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hPmonic
        (by rw [Polynomial.natDegree_one]; omega)
    refine ⟨fun P => if P = P₀ then e₀ else e₁ * e' P, ?_, ?_⟩
    · intro P hP
      by_cases hPP : P = P₀
      · subst hPP
        simp only [↓reduceIte]
        exact he₀unit
      · simp only [hPP, ↓reduceIte]
        obtain ⟨Q, hQ⟩ := he'unit P (Finset.mem_of_mem_insert_of_ne hP hPP)
        obtain ⟨Q', hQ'⟩ := he₁unit P (Finset.mem_of_mem_insert_of_ne hP hPP)
        have hPmonic : P.Monic := hmonic P hP
        have hPdeg : 1 ≤ P.natDegree := hdeg P hP
        refine ⟨Q * Q', ?_⟩
        have hmul : (e₁ * e' P) * (Q * Q') = (e₁ * Q') * (e' P * Q) := by ring
        rw [hmul]
        exact modByMonic_mul_eq_one hPmonic hPdeg hQ' hQ
    · intro v w
      have hL : ∏ P ∈ insert P₀ S', P = P₀ * L' := Finset.prod_insert hP₀
      let G₁ : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun a₀ b₀ =>
        χ P₀ a₀ b₀ * Char2Chowla.Part17d.resChar P₀ ((v * e₀) %ₘ P₀ * a₀) *
          Char2Chowla.Part17d.resChar P₀ ((w * e₀) %ₘ P₀ * b₀)
      let G₂ : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun a₁ b₁ =>
        (∏ P ∈ S', χ P (a₁ %ₘ P) (b₁ %ₘ P)) *
          Char2Chowla.Part17d.resChar L' ((v * e₁) %ₘ L' * a₁) *
          Char2Chowla.Part17d.resChar L' ((w * e₁) %ₘ L' * b₁)
      have hpt : ∀ a b : (ZMod 2)[X],
          (∏ P ∈ insert P₀ S', χ P a b) * Char2Chowla.Part17d.resChar (P₀ * L') (v * a) *
            Char2Chowla.Part17d.resChar (P₀ * L') (w * b) =
          G₁ (a %ₘ P₀) (b %ₘ P₀) * G₂ (a %ₘ L') (b %ₘ L') := by
        intro a b
        rw [Finset.prod_insert hP₀]
        have hc0 : χ P₀ a b = χ P₀ (a %ₘ P₀) (b %ₘ P₀) :=
          hper P₀ (Finset.mem_insert_self P₀ S') a b
        have hprod : (∏ P ∈ S', χ P a b) =
            ∏ P ∈ S', χ P ((a %ₘ L') %ₘ P) ((b %ₘ L') %ₘ P) := by
          refine Finset.prod_congr rfl (fun P hP => ?_)
          rw [hper' P hP a b]
          have hPL' : P ∣ L' := Finset.dvd_prod_of_mem (fun Q => Q) hP
          rw [modByMonic_modByMonic_of_dvd (hmonic' P hP) hPL',
            modByMonic_modByMonic_of_dvd (hmonic' P hP) hPL']
        have hr1 : Char2Chowla.Part17d.resChar (P₀ * L') (v * a) =
            Char2Chowla.Part17d.resChar P₀ ((v * e₀) %ₘ P₀ * (a %ₘ P₀)) *
            Char2Chowla.Part17d.resChar L' ((v * e₁) %ₘ L' * (a %ₘ L')) := by
          rw [resChar_crt_split' hP₀monic hL'monic hP₀deg hbez]
          have hva0 : v * a * e₀ = (v * e₀) * a := by ring
          have hva1 : v * a * e₁ = (v * e₁) * a := by ring
          rw [hva0, hva1, resChar_mul_mod' hP₀monic, resChar_mul_mod' hL'monic]
        have hr2 : Char2Chowla.Part17d.resChar (P₀ * L') (w * b) =
            Char2Chowla.Part17d.resChar P₀ ((w * e₀) %ₘ P₀ * (b %ₘ P₀)) *
            Char2Chowla.Part17d.resChar L' ((w * e₁) %ₘ L' * (b %ₘ L')) := by
          rw [resChar_crt_split' hP₀monic hL'monic hP₀deg hbez]
          have hwb0 : w * b * e₀ = (w * e₀) * b := by ring
          have hwb1 : w * b * e₁ = (w * e₁) * b := by ring
          rw [hwb0, hwb1, resChar_mul_mod' hP₀monic, resChar_mul_mod' hL'monic]
        rw [hc0, hprod, hr1, hr2]
        dsimp only [G₁, G₂]
        ring
      have hLHS : crtWalsh (insert P₀ S') χ v w =
          (∑ a₀ : Polynomial.degreeLT (ZMod 2) P₀.natDegree,
            ∑ b₀ : Polynomial.degreeLT (ZMod 2) P₀.natDegree, G₁ a₀.1 b₀.1) *
          (∑ a₁ : Polynomial.degreeLT (ZMod 2) L'.natDegree,
            ∑ b₁ : Polynomial.degreeLT (ZMod 2) L'.natDegree, G₂ a₁.1 b₁.1) := by
        unfold crtWalsh
        rw [hL]
        have hsum : (∑ a : Polynomial.degreeLT (ZMod 2) (P₀ * L').natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) (P₀ * L').natDegree,
              (∏ P ∈ insert P₀ S', χ P a.1 b.1) *
                Char2Chowla.Part17d.resChar (P₀ * L') (v * a.1) *
                Char2Chowla.Part17d.resChar (P₀ * L') (w * b.1)) =
            ∑ a : Polynomial.degreeLT (ZMod 2) (P₀ * L').natDegree,
              ∑ b : Polynomial.degreeLT (ZMod 2) (P₀ * L').natDegree,
                G₁ (a.1 %ₘ P₀) (b.1 %ₘ P₀) * G₂ (a.1 %ₘ L') (b.1 %ₘ L') :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hpt a.1 b.1))
        rw [hsum]
        exact sum_crt_two_double_factor hP₀monic hL'monic hcopP₀L' G₁ G₂
      rw [hLHS]
      have hG1 : (∑ a₀ : Polynomial.degreeLT (ZMod 2) P₀.natDegree,
            ∑ b₀ : Polynomial.degreeLT (ZMod 2) P₀.natDegree, G₁ a₀.1 b₀.1) =
          localWalsh P₀ χ ((v * e₀) %ₘ P₀) ((w * e₀) %ₘ P₀) := (Finset.sum_comm).symm
      have hG2 : (∑ a₁ : Polynomial.degreeLT (ZMod 2) L'.natDegree,
            ∑ b₁ : Polynomial.degreeLT (ZMod 2) L'.natDegree, G₂ a₁.1 b₁.1) =
          crtWalsh S' χ ((v * e₁) %ₘ L') ((w * e₁) %ₘ L') := by
        unfold crtWalsh
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        dsimp only [G₂]
        have hprod : (∏ P ∈ S', χ P (a.1 %ₘ P) (b.1 %ₘ P)) = ∏ P ∈ S', χ P a.1 b.1 :=
          Finset.prod_congr rfl (fun P hP => (hper' P hP a.1 b.1).symm)
        rw [hprod]
      rw [hG1, hG2, he'fac]
      rw [Finset.prod_insert hP₀]
      simp only [↓reduceIte]
      refine congrArg₂ (· * ·) rfl ?_
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hne : P ≠ P₀ := fun h => hP₀ (h ▸ hP)
      simp only [hne, ↓reduceIte]
      have hPmonic : P.Monic := hmonic' P hP
      have hPdeg : 1 ≤ P.natDegree := hdeg' P hP
      obtain ⟨c, hc⟩ : P ∣ L' := Finset.dvd_prod_of_mem (fun Q => Q) hP
      have hvmod : (v * e₁) %ₘ L' = v * e₁ - L' * ((v * e₁) /ₘ L') := by
        linear_combination Polynomial.modByMonic_add_div (v * e₁) L'
      have hwmod : (w * e₁) %ₘ L' = w * e₁ - L' * ((w * e₁) /ₘ L') := by
        linear_combination Polynomial.modByMonic_add_div (w * e₁) L'
      have hv1 : P ∣ (v * e₁) %ₘ L' * e' P - v * (e₁ * e' P) := by
        rw [hvmod]
        refine ⟨-((v * e₁) /ₘ L') * e' P * c, ?_⟩
        rw [hc]; ring
      have hw1 : P ∣ (w * e₁) %ₘ L' * e' P - w * (e₁ * e' P) := by
        rw [hwmod]
        refine ⟨-((w * e₁) /ₘ L') * e' P * c, ?_⟩
        rw [hc]; ring
      have hvu : P ∣ ((v * e₁) %ₘ L' * e' P) %ₘ P - (v * (e₁ * e' P)) %ₘ P := by
        have h1' : P ∣ ((v * e₁) %ₘ L' * e' P) %ₘ P - (v * e₁) %ₘ L' * e' P :=
          dvd_modByMonic_sub P ((v * e₁) %ₘ L' * e' P)
        have h2' : P ∣ (v * e₁) %ₘ L' * e' P - v * (e₁ * e' P) := hv1
        have h3' : P ∣ v * (e₁ * e' P) - (v * (e₁ * e' P)) %ₘ P :=
          dvd_sub_comm' (a := (v * (e₁ * e' P)) %ₘ P) (b := v * (e₁ * e' P))
            (dvd_modByMonic_sub P (v * (e₁ * e' P)))
        have hsum : ((v * e₁) %ₘ L' * e' P) %ₘ P - (v * (e₁ * e' P)) %ₘ P =
            (((v * e₁) %ₘ L' * e' P) %ₘ P - (v * e₁) %ₘ L' * e' P) +
            ((v * e₁) %ₘ L' * e' P - v * (e₁ * e' P)) +
            (v * (e₁ * e' P) - (v * (e₁ * e' P)) %ₘ P) := by ring
        rw [hsum]
        exact dvd_add (dvd_add h1' h2') h3'
      have hwu : P ∣ ((w * e₁) %ₘ L' * e' P) %ₘ P - (w * (e₁ * e' P)) %ₘ P := by
        have h1' : P ∣ ((w * e₁) %ₘ L' * e' P) %ₘ P - (w * e₁) %ₘ L' * e' P :=
          dvd_modByMonic_sub P ((w * e₁) %ₘ L' * e' P)
        have h2' : P ∣ (w * e₁) %ₘ L' * e' P - w * (e₁ * e' P) := hw1
        have h3' : P ∣ w * (e₁ * e' P) - (w * (e₁ * e' P)) %ₘ P :=
          dvd_sub_comm' (a := (w * (e₁ * e' P)) %ₘ P) (b := w * (e₁ * e' P))
            (dvd_modByMonic_sub P (w * (e₁ * e' P)))
        have hsum : ((w * e₁) %ₘ L' * e' P) %ₘ P - (w * (e₁ * e' P)) %ₘ P =
            (((w * e₁) %ₘ L' * e' P) %ₘ P - (w * e₁) %ₘ L' * e' P) +
            ((w * e₁) %ₘ L' * e' P - w * (e₁ * e' P)) +
            (w * (e₁ * e' P) - (w * (e₁ * e' P)) %ₘ P) := by ring
        rw [hsum]
        exact dvd_add (dvd_add h1' h2') h3'
      exact localWalsh_congr hPmonic hPdeg χ hvu hwu

/-! ## 4. The `L¹` sum identity and the constant-fibre lemma -/

/-- **The `L¹` CRT factorization.**  The `L¹` norm of the 2D Fourier transform of the product of the
local factors is the product of the local `L¹` norms. -/
theorem crt_walsh_l1_sum (S : Finset (ZMod 2)[X])
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hmonic : ∀ P ∈ S, P.Monic) (hdeg : ∀ P ∈ S, 1 ≤ P.natDegree)
    (hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q)
    (hper : ∀ P ∈ S, ∀ A B, χ P A B = χ P (A %ₘ P) (B %ₘ P)) :
    ∃ e : (ZMod 2)[X] → (ZMod 2)[X],
      (∀ P ∈ S, ∃ Q, (e P * Q) %ₘ P = 1) ∧
      (∑ v : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
        ∑ w : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
          |crtWalsh S χ v.1 w.1|) =
        ∏ P ∈ S, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, |localWalsh P χ u.1 t.1| := by
  obtain ⟨e, he, hfac⟩ := crt_product_walsh_factorization S χ hmonic hdeg hcop hper
  refine ⟨e, he, ?_⟩
  have h1 : (∑ v : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree, |crtWalsh S χ v.1 w.1|) =
      ∑ v : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
        ∑ w : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
          ∏ P ∈ S, |localWalsh P χ ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)| := by
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    rw [hfac v.1 w.1, Finset.abs_prod]
  rw [h1]
  have h2 : ∀ v : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
      (∑ w : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S, P).natDegree,
        ∏ P ∈ S, |localWalsh P χ ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)|) =
      ∏ P ∈ S, ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        |localWalsh P χ ((v.1 * e P) %ₘ P) t.1| :=
    fun v => sum_prod_crt S hmonic hdeg hcop
      (fun P t => |localWalsh P χ ((v.1 * e P) %ₘ P) t|) e he
  simp_rw [h2]
  exact sum_prod_crt S hmonic hdeg hcop
    (fun P u => ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, |localWalsh P χ u t.1|) e he

end Char2Chowla.Part17e
