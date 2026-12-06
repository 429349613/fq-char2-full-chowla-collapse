import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part9KernelMomentAndFullSpace
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part23a1EvenOrder2sCosetCollapse
import Char2Chowla.Part23a2PartialFractionAndKernelMoment
import Char2Chowla.Part23a3RealDivisorMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset BigOperators

namespace Char2Chowla.Part23b1

/-!
# Part 23b1: Good-Fibre Cauchy–Schwarz Bound & Master `Q(0)`-Weighted Two-Term Bound

This module assembles `Part23a1`, `Part23a2`, and `Part23a3` into:

* Exponents `Cexp s = max(2, √(6s) - 1)` and `deltaTheta θ = min(θ - 1/2, (1 - θ)/2)`.
* Even-branch coset-invariance predicate `IsEvenCosetInvariant` (and instances for `univ` and
  simultaneously squarefree subfamilies).
* `good_fibre_2s_sum_bound` — good-fibre CRT + Cauchy–Schwarz + kernel-moment bound (eq. 3.6).
* `sqfull_heavy_tail_count_bound` — squarefull-heavy tail cardinality bound.
* `master_2s_q0_weighted_two_term_bound` — master `Q(0)`-weighted two-term bound on `F_{m, d}(𝔽₂)`,
  the shared analytic engine for both Theorem 1.3(i)–(ii) (`Part23b2`) and Theorem 1.3(iii) (`Part23b3`).
-/

/-! ## 0. Exponents, coset-invariance predicate, and degreeLT helpers -/

/-- The polynomial-factor exponent `C_s = max(2, √(6s) - 1)`. -/
noncomputable def Cexp (s : ℕ) : ℝ :=
  max 2 (Real.sqrt (6 * (s : ℝ)) - 1)

/-- The exponential-saving rate `δ(θ) = min(θ - 1/2, (1 - θ)/2)`. -/
noncomputable def deltaTheta (θ : ℝ) : ℝ :=
  min (θ - 1 / 2) ((1 - θ) / 2)

lemma deltaTheta_pos {θ : ℝ} (h1 : (1 : ℝ) / 2 < θ) (h2 : θ < 1) : 0 < deltaTheta θ := by
  unfold deltaTheta
  exact lt_min (by linarith) (by linarith)

lemma two_le_Cexp (s : ℕ) : (2 : ℝ) ≤ Cexp s := le_max_left _ _

lemma sqrt_six_sub_one_le_Cexp (s : ℕ) : Real.sqrt (6 * (s : ℝ)) - 1 ≤ Cexp s := le_max_right _ _

lemma Cexp_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : Cexp s₁ ≤ Cexp s₂ := by
  unfold Cexp
  refine max_le_max_left 2 ?_
  have hs : 6 * (s₁ : ℝ) ≤ 6 * (s₂ : ℝ) := by
    have : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast h
    linarith
  linarith [Real.sqrt_le_sqrt hs]

/-- **Even-branch coset-invariance predicate**: membership of `F = F₀² + X F₁² ∈ F_{m, d}(𝔽₂)`
in `A` depends solely on `(F₁, F₀ mod F₁)`. -/
def IsEvenCosetInvariant (m d : ℕ) (A : Finset (Part7.FamilyFmd m d)) : Prop :=
  ∀ (F₀ F₀' : Part7.MonicDeg m) (F₁ : Polynomial.degreeLT (ZMod 2) (d + 1)),
    F₁.1 ∣ (F₀.1 - F₀'.1) →
      (Part7.fmdEquiv m d (F₀, F₁) ∈ A ↔ Part7.fmdEquiv m d (F₀', F₁) ∈ A)

/-- The full family `F_{m, d}(𝔽₂)` is even-branch coset-invariant. -/
theorem isEvenCosetInvariant_univ (m d : ℕ) :
    IsEvenCosetInvariant m d (Finset.univ : Finset (Part7.FamilyFmd m d)) :=
  fun _ _ _ _ => by simp

open Classical in
/-- Any simultaneously squarefree subfamily `F_{m, d}^{adm}(h̃)` is even-branch coset-invariant. -/
theorem isEvenCosetInvariant_admissible (m d L : ℕ) (h_tilde : Fin L → (ZMod 2)[X]) :
    IsEvenCosetInvariant m d
      ((Finset.univ : Finset (Part7.FamilyFmd m d)).filter
        (fun F => ∀ j : Fin L, Squarefree (F.1 + (h_tilde j) ^ 2))) := by
  intro F₀ F₀' F₁ hdvd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff : ∀ j : Fin L,
      Squarefree ((Part7.fmdEquiv m d (F₀, F₁)).1 + (h_tilde j) ^ 2) ↔
      Squarefree ((Part7.fmdEquiv m d (F₀', F₁)).1 + (h_tilde j) ^ 2) := by
    intro j
    have hsq : ∀ (G : Part7.MonicDeg m),
        Squarefree ((Part7.fmdEquiv m d (G, F₁)).1 + (h_tilde j) ^ 2) ↔
          IsCoprime (G.1 + h_tilde j) F₁.1 := by
      intro G
      have heq : (Part7.fmdEquiv m d (G, F₁)).1 + (h_tilde j) ^ 2 =
          Part7.cosetPoly F₁.1 (G.1 + h_tilde j) 0 := by
        change G.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h_tilde j) ^ 2 =
          (G.1 + h_tilde j + F₁.1 * 0) ^ 2 + Polynomial.X * F₁.1 ^ 2
        have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
        have hadd : (G.1 + h_tilde j) ^ 2 = G.1 ^ 2 + (h_tilde j) ^ 2 := by
          calc (G.1 + h_tilde j) ^ 2 = G.1 ^ 2 + (h_tilde j) ^ 2 + 2 * (G.1 * h_tilde j) := by ring
            _ = G.1 ^ 2 + (h_tilde j) ^ 2 := by rw [h2, zero_mul, add_zero]
        rw [mul_zero, add_zero, hadd]; ring
      rw [heq]
      constructor
      · intro hsf
        by_contra hnc
        have hz := Part7.coset_mobius_product_eq_zero_of_not_coprime F₁.1 (G.1 + h_tilde j) 0 0
          (Or.inl hnc)
        have h0 : Part7.cosetPoly F₁.1 (G.1 + h_tilde j) 0 + (0 : (ZMod 2)[X]) ^ 2 =
            Part7.cosetPoly F₁.1 (G.1 + h_tilde j) 0 := by simp
        rw [h0] at hz
        have hmu0 := mul_self_eq_zero.mp hz
        rw [Part7.mu_eq_pow_factors _ hsf] at hmu0
        exact pow_ne_zero _ (by decide) hmu0
      · intro hc
        exact (Part7.coset_mobius_product_pm_one F₁.1 (G.1 + h_tilde j) 0 0 hc
          (by simpa using hc)).1
    rw [hsq F₀, hsq F₀']
    obtain ⟨q, hq⟩ := hdvd
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨u, v + u * q, ?_⟩
      have h1 : F₀.1 = F₀'.1 + F₁.1 * q := by linear_combination hq
      rw [h1] at huv; linear_combination huv
    · rintro ⟨u, v, huv⟩
      refine ⟨u, v - u * q, ?_⟩
      have h1 : F₀'.1 = F₀.1 - F₁.1 * q := by linear_combination -hq
      rw [h1] at huv; linear_combination huv
  exact ⟨fun H j => (hiff j).mp (H j), fun H j => (hiff j).mpr (H j)⟩

lemma card_degreeLT_zmod2 (n : ℕ) :
    Fintype.card (Polynomial.degreeLT (ZMod 2) n) = 2 ^ n := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma mem_degreeLT_of_natDegree_lt {k : ℕ} {p : (ZMod 2)[X]} (h : p.natDegree < k) :
    p ∈ Polynomial.degreeLT (ZMod 2) k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma natDegree_lt_of_mem_degreeLT {k : ℕ} {p : (ZMod 2)[X]} (hk : 1 ≤ k)
    (h : p ∈ Polynomial.degreeLT (ZMod 2) k) : p.natDegree < k := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp; omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp h)

lemma eq_zero_of_mem_degreeLT_zero {p : (ZMod 2)[X]}
    (h : p ∈ Polynomial.degreeLT (ZMod 2) 0) : p = 0 := by
  by_contra hne
  have h1 := Polynomial.mem_degreeLT.mp h
  rw [Polynomial.degree_eq_natDegree hne] at h1
  exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp h1)

/-! ## 1. Good-fibre CRT + Cauchy–Schwarz + kernel-moment sum bound -/

/-- Two-factor CRT bijection `degreeLT (deg (A * B)) ≃ degreeLT (deg A) × degreeLT (deg B)` for
coprime monic `A, B : (ZMod 2)[X]`. -/
private noncomputable def crtTwoEquiv {A B : (ZMod 2)[X]} (hA : A.Monic) (hB : B.Monic)
    (hcop : IsCoprime A B) :
    Polynomial.degreeLT (ZMod 2) (A * B).natDegree ≃
      Polynomial.degreeLT (ZMod 2) A.natDegree × Polynomial.degreeLT (ZMod 2) B.natDegree := by
  let modM : ∀ (M : (ZMod 2)[X]), M.Monic → (ZMod 2)[X] → Polynomial.degreeLT (ZMod 2) M.natDegree :=
    fun M hM f => ⟨f %ₘ M, by
      by_cases h0 : M.natDegree = 0
      · rw [Polynomial.eq_one_of_monic_natDegree_zero hM h0, Polynomial.modByMonic_one]
        exact Submodule.zero_mem _
      · exact mem_degreeLT_of_natDegree_lt
          (Polynomial.natDegree_modByMonic_lt f hM (Part11.ne_one_of_one_le_natDegree (by omega)))⟩
  let φ : Polynomial.degreeLT (ZMod 2) (A * B).natDegree →
      Polynomial.degreeLT (ZMod 2) A.natDegree × Polynomial.degreeLT (ZMod 2) B.natDegree :=
    fun R => (modM A hA R.1, modM B hB R.1)
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro R₁ R₂ hEq
      have h1 : A ∣ R₁.1 - R₂.1 := by
        have hm := congrArg (fun p => p.1.1) hEq
        dsimp only [φ, modM] at hm
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hA, Polynomial.sub_modByMonic, hm, sub_self]
      have h2 : B ∣ R₁.1 - R₂.1 := by
        have hm := congrArg (fun p => p.2.1) hEq
        dsimp only [φ, modM] at hm
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hB, Polynomial.sub_modByMonic, hm, sub_self]
      have hAB : A * B ∣ R₁.1 - R₂.1 := hcop.mul_dvd h1 h2
      apply Subtype.ext
      by_cases h0 : (A * B).natDegree = 0
      · have hR1 : R₁.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₁.2
        have hR2 : R₂.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₂.2
        rw [eq_zero_of_mem_degreeLT_zero hR1, eq_zero_of_mem_degreeLT_zero hR2]
      · by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hAB (sub_ne_zero.mpr hne)
        have hlt : (R₁.1 - R₂.1).natDegree < (A * B).natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            (max_lt (natDegree_lt_of_mem_degreeLT (by omega) R₁.2)
              (natDegree_lt_of_mem_degreeLT (by omega) R₂.2))
        omega
    · rw [Fintype.card_prod, card_degreeLT_zmod2, card_degreeLT_zmod2, card_degreeLT_zmod2,
        ← pow_add, hA.natDegree_mul hB]
  exact Equiv.ofBijective φ hbij

private lemma irredSupp_M0_card_le {L : ℕ} (h : Fin L → (ZMod 2)[X]) {F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) :
    (Part17a.irredSupp (Part23a1.M0 h F₁)).card ≤ (Part17a.irredSupp F₁).card := by
  refine Finset.card_le_card fun P hP => ?_
  have hPp := (Part23a2.prime_mem_irredSupp_props hP).1
  have hPdvdM₀ : P ∣ Part23a1.M0 h F₁ :=
    (Part17a.dvd_iff_mult_pos hPp (Part23a1.M0_ne_zero h F₁)).mpr (Part17a.mult_pos_of_mem_irredSupp hP)
  have hPdvdF₁ : P ∣ F₁ := by
    rw [Part17a.eq_sqfreePart_mul_sqfullPart hF₁, Part23a1.sqfreePart_eq_M0_mul_G0 h F₁]
    exact dvd_trans hPdvdM₀ ⟨Part23a1.G0 h F₁ * Part17a.sqfullPart F₁, by ring⟩
  exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Part17a.dvd_iff_mult_pos hPp hF₁).mp hPdvdF₁))

open Classical in
/-- Pointwise `Q`-slice Dickson bound for a single residue `R ∈ degreeLT F₁.natDegree`. -/
private lemma good_fibre_pointwise_bound
    (s m : ℕ) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h)
    (F₁ : (ZMod 2)[X]) (hF₁ne : F₁ ≠ 0) (hd₁ : 1 ≤ F₁.natDegree) (hm : F₁.natDegree < m)
    (hdeg : m + Part23a1.Hmax h ≤ 2 * F₁.natDegree)
    (hM0 : m - F₁.natDegree ≤ (Part23a1.M0 h F₁).natDegree)
    (w : (ZMod 2)[X] → ZMod 2 → ℝ) (hw : ∀ R c, |w R c| ≤ 1)
    (R : Polynomial.degreeLT (ZMod 2) F₁.natDegree) :
    let M₀ := Part23a1.M0 h F₁
    let remM0 : Polynomial.degreeLT (ZMod 2) M₀.natDegree :=
      ⟨R.1 %ₘ M₀, mem_degreeLT_of_natDegree_lt
        (Polynomial.natDegree_modByMonic_lt R.1 (Part23a1.M0_monic h F₁)
          (Part11.ne_one_of_one_le_natDegree (le_trans (Nat.sub_pos_of_lt hm) hM0)))⟩
    |∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
      w R.1 (Q.1.coeff 0) *
        ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
      if ∀ j : Fin (2 * s), IsCoprime (remM0.1 + h j) M₀ then
        2 * Real.sqrt ((2 : ℝ) ^ (Part23a1.shiftDelta h).natDegree * (2 : ℝ) ^ (m - F₁.natDegree)) *
          Real.sqrt (Fintype.card (LinearMap.ker (Part7.radicalMap
            (Part23a1.polarBilinMod (m - F₁.natDegree) M₀ (Part23a2.pfModM0 s h F₁ remM0).1))) : ℝ)
      else 0 := by
  dsimp only
  let d' := F₁.natDegree
  let k := m - d'
  let M₀ := Part23a1.M0 h F₁
  let Δ := (Part23a1.shiftDelta h).natDegree
  let remM0 : Polynomial.degreeLT (ZMod 2) M₀.natDegree :=
    ⟨R.1 %ₘ M₀, mem_degreeLT_of_natDegree_lt
      (Polynomial.natDegree_modByMonic_lt R.1 (Part23a1.M0_monic h F₁)
        (Part11.ne_one_of_one_le_natDegree (le_trans (Nat.sub_pos_of_lt hm) hM0)))⟩
  by_cases hcop : ∀ j : Fin (2 * s), IsCoprime (R.1 + h j) F₁
  · have hcompat := Part23a2.polarBilinMod_eq_pfModM0 k s h F₁ R.1 hF₁ne hcop
    have hcop₀ : ∀ j : Fin (2 * s), IsCoprime (remM0.1 + h j) M₀ := hcompat.1
    rw [ite_eq_left hcop₀]
    have hsplitQ :
        (∑ Q : Polynomial.degreeLT (ZMod 2) k,
          w R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)) =
        w R.1 0 * (∑ Q ∈ Finset.univ.filter (fun Q : Polynomial.degreeLT (ZMod 2) k => Q.1.coeff 0 = 0),
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)) +
        w R.1 1 * (∑ Q ∈ Finset.univ.filter (fun Q : Polynomial.degreeLT (ZMod 2) k => Q.1.coeff 0 = 1),
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun Q : Polynomial.degreeLT (ZMod 2) k => Q.1.coeff 0 = 0)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2]
      · have hf1 : Finset.univ.filter (fun Q : Polynomial.degreeLT (ZMod 2) k => ¬ Q.1.coeff 0 = 0) =
            Finset.univ.filter (fun Q : Polynomial.degreeLT (ZMod 2) k => Q.1.coeff 0 = 1) := by
          ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h01 : ∀ x : ZMod 2, (¬ x = 0) ↔ x = 1 := by decide
          exact h01 (Q.1.coeff 0)
        rw [hf1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2]
    have hslice : ∀ c : ZMod 2,
        |∑ Q ∈ Finset.univ.filter (fun Q : Polynomial.degreeLT (ZMod 2) k => Q.1.coeff 0 = c),
          ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
        Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k) *
          Real.sqrt (Fintype.card (LinearMap.ker (Part7.radicalMap
            (Part23a1.polarBilinMod k M₀ (Part23a2.pfModM0 s h F₁ remM0).1))) : ℝ) := by
      intro c
      have hb := Part23a1.coset_2s_dickson_slice_bound s m h hinj F₁ R.1 hF₁ne hd₁ hm hdeg R.2 hcop c
      refine hb.trans_eq ?_
      rw [hcompat.2, Real.sqrt_mul (by positivity)]
    rw [hsplitQ]
    calc |w R.1 0 * _ + w R.1 1 * _|
        ≤ |w R.1 0 * _| + |w R.1 1 * _| := abs_add_le _ _
      _ = |w R.1 0| * |_| + |w R.1 1| * |_| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * _ + 1 * _ :=
          add_le_add (mul_le_mul (hw R.1 0) (hslice 0) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hw R.1 1) (hslice 1) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  · push Not at hcop
    have hz : (∑ Q : Polynomial.degreeLT (ZMod 2) k,
          w R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun Q _ => ?_
      have h0 := Part23a1.coset2s_mobius_prod_eq_zero_of_not_coprime h F₁ R.1
        (Polynomial.X ^ k + Q.1) hcop
      change w R.1 (Q.1.coeff 0) *
        ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPoly F₁ R.1 (Polynomial.X ^ k + Q.1) + (h j) ^ 2) : ℤ) : ℝ) = 0
      rw [h0]; simp
    rw [hz, abs_zero]
    split_ifs <;> positivity

open Classical in
/-- Cauchy–Schwarz + partial-fraction fibre + concrete kernel-moment bound over `R₀ mod M₀`. -/
private lemma good_fibre_cauchy_schwarz_bound
    (s k : ℕ) (hs : 1 ≤ s) (hk1 : 1 ≤ k) (h : Fin (2 * s) → (ZMod 2)[X])
    (F₁ : (ZMod 2)[X]) (hF₁ne : F₁ ≠ 0) (hM0 : k ≤ (Part23a1.M0 h F₁).natDegree) :
    let M₀ := Part23a1.M0 h F₁
    let kerCard : Polynomial.degreeLT (ZMod 2) M₀.natDegree → ℝ := fun c =>
      (Fintype.card (LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M₀ c.1))) : ℝ)
    (∑ R₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M₀.natDegree)).filter
        (fun R₀ => ∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀),
        Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ R₀))) ≤
      Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp M₀).card *
        (2 : ℝ) ^ M₀.natDegree := by
  classical
  set M₀ := Part23a1.M0 h F₁
  set d₀ := M₀.natDegree
  set om := (Part17a.irredSupp M₀).card
  let kerCard : Polynomial.degreeLT (ZMod 2) d₀ → ℝ := fun c =>
    (Fintype.card (LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M₀ c.1))) : ℝ)
  set Rgood := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) d₀)).filter
    (fun R₀ => ∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀)
  have hCS_sq : (∑ R₀ ∈ Rgood, Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ R₀))) ^ 2 ≤
      (2 : ℝ) ^ d₀ * (((2 * s : ℕ) ^ om : ℝ) * ((1 + 3 ^ om : ℝ) * (2 : ℝ) ^ d₀)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rgood (fun _ => (1 : ℝ))
      (fun R₀ => Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ R₀)))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_eq : (∑ R₀ ∈ Rgood, Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ R₀)) ^ 2) =
        ∑ R₀ ∈ Rgood, kerCard (Part23a2.pfModM0 s h F₁ R₀) :=
      Finset.sum_congr rfl fun R₀ _ => Real.sq_sqrt (Nat.cast_nonneg _)
    rw [hsq_eq] at hcs
    have hcard_Rgood : (Rgood.card : ℝ) ≤ (2 : ℝ) ^ d₀ := by
      have : Rgood.card ≤ Fintype.card (Polynomial.degreeLT (ZMod 2) d₀) := Finset.card_le_univ _
      rw [card_degreeLT_zmod2] at this; exact_mod_cast this
    have hfib_sum : (∑ R₀ ∈ Rgood, kerCard (Part23a2.pfModM0 s h F₁ R₀)) ≤
        ((2 * s : ℕ) ^ om : ℝ) * ∑ c : Polynomial.degreeLT (ZMod 2) d₀, kerCard c := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := Part23a2.pfModM0 s h F₁) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have hconst : (∑ R₀ ∈ Rgood.filter (fun R₀ => Part23a2.pfModM0 s h F₁ R₀ = c),
          kerCard (Part23a2.pfModM0 s h F₁ R₀)) =
          ((Rgood.filter (fun R₀ => Part23a2.pfModM0 s h F₁ R₀ = c)).card : ℝ) * kerCard c := by
        rw [Finset.sum_congr rfl (fun R₀ hR₀ => by rw [(Finset.mem_filter.mp hR₀).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hfilt_eq : Rgood.filter (fun R₀ => Part23a2.pfModM0 s h F₁ R₀ = c) =
          Finset.univ.filter (fun R₀ => (∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀) ∧
            Part23a2.pfModM0 s h F₁ R₀ = c) := by ext R₀; simp [Rgood]
      rw [hfilt_eq]
      exact_mod_cast Part23a2.partial_fraction_mod_M0_fibre_card_le s hs h F₁ hF₁ne c
    have hkm : (∑ c : Polynomial.degreeLT (ZMod 2) d₀, kerCard c) ≤
        (1 + 3 ^ om : ℝ) * (2 : ℝ) ^ d₀ := by
      have hnat := Part23a2.polarBilinMod_all_c_kernel_moment_bound
        (Part23a1.M0_monic h F₁) (Part23a1.M0_squarefree h F₁) hk1 hM0
      have hcast : ((∑ c : Polynomial.degreeLT (ZMod 2) d₀,
          Fintype.card (LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M₀ c.1))) : ℕ) : ℝ) ≤
          (((1 + 3 ^ om) * 2 ^ d₀ : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [kerCard] using hcast
    calc (∑ R₀ ∈ Rgood, Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ R₀))) ^ 2
        ≤ (Rgood.card : ℝ) * ∑ R₀ ∈ Rgood, kerCard (Part23a2.pfModM0 s h F₁ R₀) := hcs
      _ ≤ (2 : ℝ) ^ d₀ * (((2 * s : ℕ) ^ om : ℝ) * ((1 + 3 ^ om : ℝ) * (2 : ℝ) ^ d₀)) :=
          mul_le_mul hcard_Rgood (hfib_sum.trans (mul_le_mul_of_nonneg_left hkm (by positivity)))
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ om := by exact_mod_cast Nat.one_le_pow om 3 (by decide)
  have hsq : (∑ R₀ ∈ Rgood, Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ R₀))) ^ 2 ≤
      (Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ om * (2 : ℝ) ^ d₀) ^ 2 := by
    refine hCS_sq.trans ?_
    have hrhs : (Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ om * (2 : ℝ) ^ d₀) ^ 2 =
        (2 : ℝ) ^ d₀ * (((2 * s : ℕ) ^ om : ℝ) * (2 * (3 : ℝ) ^ om * (2 : ℝ) ^ d₀)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul, mul_comm om 2,
        pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * (s : ℝ))]
      have h6 : (6 * (s : ℝ)) ^ om = ((2 * s : ℕ) ^ om : ℝ) * (3 : ℝ) ^ om := by
        push_cast; rw [← mul_pow]; congr 1; ring
      rw [h6]; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)) (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Good-fibre `2s`-point sum bound (eq. 3.6 of the paper)** with arbitrary bounded `Q(0)`-weights. -/
theorem good_fibre_2s_sum_bound
    (s m : ℕ) (hs : 1 ≤ s) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h)
    (F₁ : (ZMod 2)[X]) (hF₁ne : F₁ ≠ 0) (hd₁ : 1 ≤ F₁.natDegree) (hm : F₁.natDegree < m)
    (hdeg : m + Part23a1.Hmax h ≤ 2 * F₁.natDegree)
    (hM0 : m - F₁.natDegree ≤ (Part23a1.M0 h F₁).natDegree)
    (w : (ZMod 2)[X] → ZMod 2 → ℝ) (hw : ∀ R c, |w R c| ≤ 1) :
    (∑ R : Polynomial.degreeLT (ZMod 2) F₁.natDegree,
      |∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        w R.1 (Q.1.coeff 0) *
          ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)|) ≤
      2 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h).natDegree : ℝ) / 2) *
        (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁).card *
        (2 : ℝ) ^ ((F₁.natDegree : ℝ) + ((m - F₁.natDegree : ℕ) : ℝ) / 2) := by
  classical
  set d' := F₁.natDegree
  set k := m - d'
  set M₀ := Part23a1.M0 h F₁
  set Mrem := Part23a1.G0 h F₁ * Part17a.sqfullPart F₁
  set d₀ := M₀.natDegree
  set Δ := (Part23a1.shiftDelta h).natDegree
  set om := (Part17a.irredSupp M₀).card
  have hk1 : 1 ≤ k := by omega
  have hM₀m : M₀.Monic := Part23a1.M0_monic h F₁
  have hMrem_m : Mrem.Monic := (Part23a1.G0_monic h F₁).mul (Part17a.monic_of_ne_zero (Part17a.sqfullPart_ne_zero F₁))
  have hcopM : IsCoprime M₀ Mrem := Part23a1.isCoprime_M0_G0_mul_sqfullPart h F₁
  have hF₁fac : F₁ = M₀ * Mrem := by
    rw [Part17a.eq_sqfreePart_mul_sqfullPart hF₁ne, Part23a1.sqfreePart_eq_M0_mul_G0 h F₁]; ring
  have hd'_eq : d' = d₀ + Mrem.natDegree := by
    have := congrArg Polynomial.natDegree hF₁fac
    rwa [hM₀m.natDegree_mul hMrem_m] at this
  let remM0 : Polynomial.degreeLT (ZMod 2) d' → Polynomial.degreeLT (ZMod 2) d₀ := fun R =>
    ⟨R.1 %ₘ M₀, mem_degreeLT_of_natDegree_lt
      (Polynomial.natDegree_modByMonic_lt R.1 hM₀m (Part11.ne_one_of_one_le_natDegree (by omega)))⟩
  let kerCard : Polynomial.degreeLT (ZMod 2) d₀ → ℝ := fun c =>
    (Fintype.card (LinearMap.ker (Part7.radicalMap (Part23a1.polarBilinMod k M₀ c.1))) : ℝ)
  let eCRT : Polynomial.degreeLT (ZMod 2) d' ≃
      Polynomial.degreeLT (ZMod 2) d₀ × Polynomial.degreeLT (ZMod 2) Mrem.natDegree :=
    (Equiv.cast (congrArg (fun n => (Polynomial.degreeLT (ZMod 2) n : Type))
      (show d' = (M₀ * Mrem).natDegree by rw [← hF₁fac]))).trans
      (crtTwoEquiv hM₀m hMrem_m hcopM)
  have hsum_crt :
      (∑ R : Polynomial.degreeLT (ZMod 2) d',
        if ∀ j : Fin (2 * s), IsCoprime ((remM0 R).1 + h j) M₀ then
          2 * Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k) * Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ (remM0 R)))
        else 0) =
      (2 : ℝ) ^ Mrem.natDegree * (2 * Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k)) *
        ∑ R₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) d₀)).filter
          (fun R₀ => ∀ j : Fin (2 * s), IsCoprime (R₀.1 + h j) M₀),
          Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ R₀)) := by
    have h1 : ∀ R : Polynomial.degreeLT (ZMod 2) d', (eCRT R).1 = remM0 R := by
      intro R; apply Subtype.ext; dsimp only [eCRT, remM0]
      have hcast_val : ∀ (a b : ℕ) (hab : a = b) (x : Polynomial.degreeLT (ZMod 2) a),
          (Equiv.cast (congrArg (fun n => (Polynomial.degreeLT (ZMod 2) n : Type)) hab) x).1 = x.1 := by
        intro a b hab x; subst hab; rfl
      have hc := hcast_val d' (M₀ * Mrem).natDegree (show d' = (M₀ * Mrem).natDegree by rw [← hF₁fac]) R
      exact congrArg (fun p => p %ₘ M₀) hc
    have heq := Fintype.sum_equiv eCRT
      (fun R => if ∀ j : Fin (2 * s), IsCoprime ((remM0 R).1 + h j) M₀ then
          2 * Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k) * Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ (remM0 R)))
        else 0)
      (fun p => if ∀ j : Fin (2 * s), IsCoprime (p.1.1 + h j) M₀ then
          2 * Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k) * Real.sqrt (kerCard (Part23a2.pfModM0 s h F₁ p.1))
        else 0)
      (fun R => by rw [h1 R])
    rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, card_degreeLT_zmod2, nsmul_eq_mul]
    rw [← Finset.sum_filter, ← Finset.mul_sum]; push_cast; ring
  have hRgood_le := good_fibre_cauchy_schwarz_bound s k hs hk1 h F₁ hF₁ne hM0
  have hom_le : (Real.sqrt (6 * (s : ℝ))) ^ om ≤ (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁).card := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt (6 * (s : ℝ)) := by
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      exact Real.one_le_sqrt.mpr (by linarith)
    exact pow_le_pow_right₀ hge1 (irredSupp_M0_card_le h hF₁ne)
  calc (∑ R : Polynomial.degreeLT (ZMod 2) d', _)
      ≤ _ := Finset.sum_le_sum fun R _ =>
          good_fibre_pointwise_bound s m h hinj F₁ hF₁ne hd₁ hm hdeg hM0 w hw R
    _ = (2 : ℝ) ^ Mrem.natDegree * (2 * Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k)) * _ := hsum_crt
    _ ≤ (2 : ℝ) ^ Mrem.natDegree * (2 * Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k)) *
          (Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ om * (2 : ℝ) ^ d₀) :=
        mul_le_mul_of_nonneg_left hRgood_le (by positivity)
    _ ≤ (2 : ℝ) ^ Mrem.natDegree * (2 * Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k)) *
          (Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁).card * (2 : ℝ) ^ d₀) := by gcongr
    _ = 2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) *
          (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁).card *
          (2 : ℝ) ^ ((d' : ℝ) + (k : ℝ) / 2) := by
        have hsqrtΔk : Real.sqrt ((2 : ℝ) ^ Δ * (2 : ℝ) ^ k) =
            (2 : ℝ) ^ ((Δ : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast (2 : ℝ) Δ, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1 <;> congr 1 <;> ring
        have hpow_d' : (2 : ℝ) ^ Mrem.natDegree * (2 : ℝ) ^ d₀ = (2 : ℝ) ^ (d' : ℝ) := by
          rw [← pow_add, show Mrem.natDegree + d₀ = d' by omega, Real.rpow_natCast]
        rw [hsqrtΔk, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hpow_d']; ring

/-! ## 2. Squarefull-heavy tail count and geometric sum helpers -/

private lemma geom_sum_inv_sqrt2_le_four (N : ℕ) :
    (∑ t ∈ Finset.range N, ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ t) ≤ 4 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_sq : r ^ 2 = 1 / 2 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hr_lt : r ≤ 3 / 4 := by
    have hsq : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [hr_sq]; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hne : r ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
  rw [hrew]
  calc (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
    _ ≤ 1 / (1 / 4) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 4 := by norm_num

private lemma geom_sum_two_neg_three_halves_le_two (N : ℕ) :
    (∑ t ∈ Finset.range N, ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ t) ≤ 2 := by
  set r : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 2)
  have hr_le : r ≤ 1 / 2 := by
    have h1 : r ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa [Real.rpow_neg_one] using h1
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hne : r ≠ 1 := by linarith
  rw [geom_sum_eq hne]
  have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
  rw [hrew]
  calc (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
    _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 2 := by norm_num

/-- **Squarefull-heavy tail count for a fixed degree `d'`**:
`#{F₁ ∈ MonicDeg d' : deg M₀(h) < m - d'} ≤ 16 · 2^{Δ/2} · 2^{m/2}`. -/
theorem sqfull_heavy_tail_count_bound
    {L : ℕ} (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) (m d' : ℕ) :
    (((Finset.univ : Finset (Part7.MonicDeg d')).filter
        (fun F₁ => (Part23a1.M0 h F₁.1).natDegree < m - d')).card : ℝ) ≤
      16 * (2 : ℝ) ^ (((Part23a1.shiftDelta h).natDegree : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  classical
  set Δ := (Part23a1.shiftDelta h).natDegree
  set Bad := (Finset.univ : Finset (Part7.MonicDeg d')).filter
    (fun F₁ => (Part23a1.M0 h F₁.1).natDegree < m - d')
  by_cases hsmall : 2 * d' ≤ m + Δ
  · have hcard : (Bad.card : ℝ) ≤ (2 : ℝ) ^ d' := by
      have : Bad.card ≤ Fintype.card (Part7.MonicDeg d') := Finset.card_le_univ _
      rw [Part7.card_monic_deg_zmod2] at this; exact_mod_cast this
    have hpow : (2 : ℝ) ^ d' ≤ (2 : ℝ) ^ ((Δ : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hcast : (2 * d' : ℝ) ≤ (m : ℝ) + (Δ : ℝ) := by exact_mod_cast hsmall
      linarith
    have hp : 0 ≤ (2 : ℝ) ^ ((Δ : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
    nlinarith
  · push Not at hsmall
    set h₀ := 2 * d' - m - Δ
    have hdeg_ge : ∀ F₁ ∈ Bad, h₀ ≤ (Part17a.sqfullPart F₁.1).natDegree ∧
        (Part17a.sqfullPart F₁.1).natDegree ≤ d' := by
      intro F₁ hF₁
      have hM0lt : (Part23a1.M0 h F₁.1).natDegree < m - d' := (Finset.mem_filter.mp hF₁).2
      have hfac : F₁.1 = Part23a1.M0 h F₁.1 * Part23a1.G0 h F₁.1 * Part17a.sqfullPart F₁.1 := by
        conv_lhs => rw [Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero, Part23a1.sqfreePart_eq_M0_mul_G0 h F₁.1]
      have hsum : d' = (Part23a1.M0 h F₁.1).natDegree + (Part23a1.G0 h F₁.1).natDegree +
          (Part17a.sqfullPart F₁.1).natDegree := by
        have := congrArg Polynomial.natDegree hfac
        rw [F₁.2.2, ((Part23a1.M0_monic h F₁.1).mul (Part23a1.G0_monic h F₁.1)).natDegree_mul
          (Part17a.monic_of_ne_zero (Part17a.sqfullPart_ne_zero F₁.1)),
          (Part23a1.M0_monic h F₁.1).natDegree_mul (Part23a1.G0_monic h F₁.1)] at this
        exact this
      have hGΔ : (Part23a1.G0 h F₁.1).natDegree ≤ Δ := Part23a1.G0_natDegree_le_shiftDelta hinj F₁.1
      omega
    have hfib : (Bad.card : ℝ) = ∑ hd ∈ Finset.Icc h₀ d',
        ((Bad.filter (fun F₁ => (Part17a.sqfullPart F₁.1).natDegree = hd)).card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1
      exact Finset.card_eq_sum_card_fiberwise fun F₁ hF₁ => Finset.mem_Icc.mpr (hdeg_ge F₁ hF₁)
    have hinv4 : (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
      set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
      have hr_sq : r ^ 2 = 1 / 2 := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hr_le : r ≤ 3 / 4 := le_of_sq_le_sq (by rw [hr_sq]; norm_num) (by norm_num)
      rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith
    have hlayer : ∀ hd ∈ Finset.Icc h₀ d',
        ((Bad.filter (fun F₁ => (Part17a.sqfullPart F₁.1).natDegree = hd)).card : ℝ) ≤
          4 * (2 : ℝ) ^ ((d' : ℝ) - (hd : ℝ) / 2) := by
      intro hd hhd
      have hle : hd ≤ d' := (Finset.mem_Icc.mp hhd).2
      let emb : {F₁ : Part7.MonicDeg d' // F₁ ∈ Bad.filter (fun F₁ => (Part17a.sqfullPart F₁.1).natDegree = hd)} →
          Part7.MonicDeg (d' - hd) × Part17a.sqfullPolyFinset hd := fun ⟨F₁, hF₁⟩ =>
        let hhd_eq : (Part17a.sqfullPart F₁.1).natDegree = hd := (Finset.mem_filter.mp hF₁).2
        let hM1m := Part17a.monic_of_ne_zero (Part17a.sqfreePart_ne_zero F₁.1)
        let hHm := Part17a.monic_of_ne_zero (Part17a.sqfullPart_ne_zero F₁.1)
        let hM1deg : (Part17a.sqfreePart F₁.1).natDegree = d' - hd := by
          have := congrArg Polynomial.natDegree (Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero)
          rw [F₁.2.2, hM1m.natDegree_mul hHm, hhd_eq] at this; omega
        (⟨Part17a.sqfreePart F₁.1, hM1m, hM1deg⟩,
         ⟨Part17a.sqfullPart F₁.1, Part17a.mem_sqfullPolyFinset.mpr
           ⟨Part17a.sqfullPart_isSquarefull F₁.1, hhd_eq⟩⟩)
      have hinj_emb : Function.Injective emb := by
        rintro ⟨F₁, _⟩ ⟨F₂, _⟩ hEq
        have e1 : Part17a.sqfreePart F₁.1 = Part17a.sqfreePart F₂.1 := congrArg (fun p => p.1.1) hEq
        have e2 : Part17a.sqfullPart F₁.1 = Part17a.sqfullPart F₂.1 := congrArg (fun p => p.2.1) hEq
        apply Subtype.ext; apply Subtype.ext
        rw [Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero,
          Part17a.eq_sqfreePart_mul_sqfullPart F₂.2.1.ne_zero, e1, e2]
      have hcard_nat : (Bad.filter (fun F₁ => (Part17a.sqfullPart F₁.1).natDegree = hd)).card ≤
          2 ^ (d' - hd) * (Part17a.sqfullPolyFinset hd).card := by
        have h1 := Fintype.card_le_of_injective emb hinj_emb
        rwa [Fintype.card_coe, Fintype.card_prod, Part7.card_monic_deg_zmod2, Fintype.card_coe] at h1
      have hsqf_R : ((Part17a.sqfullPolyFinset hd).card : ℝ) ≤ 4 * (2 : ℝ) ^ ((hd : ℝ) / 2) := by
        rw [Part17a.card_sqfullPolyFinset]
        exact (Part17a.sqfull_monic_card_bound hd).trans (mul_le_mul_of_nonneg_right hinv4 (by positivity))
      have hcard_R : ((Bad.filter (fun F₁ => (Part17a.sqfullPart F₁.1).natDegree = hd)).card : ℝ) ≤
          (2 : ℝ) ^ (d' - hd) * (4 * (2 : ℝ) ^ ((hd : ℝ) / 2)) := by
        have h1 : (((Bad.filter (fun F₁ => (Part17a.sqfullPart F₁.1).natDegree = hd)).card : ℕ) : ℝ) ≤
            ((2 ^ (d' - hd) * (Part17a.sqfullPolyFinset hd).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        push_cast at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hsqf_R (by positivity))
      refine hcard_R.trans_eq ?_
      have hpow : (2 : ℝ) ^ (d' - hd) * (2 : ℝ) ^ ((hd : ℝ) / 2) = (2 : ℝ) ^ ((d' : ℝ) - (hd : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; rw [Nat.cast_sub hle]; ring
      calc (2 : ℝ) ^ (d' - hd) * (4 * (2 : ℝ) ^ ((hd : ℝ) / 2))
          = 4 * ((2 : ℝ) ^ (d' - hd) * (2 : ℝ) ^ ((hd : ℝ) / 2)) := by ring
        _ = 4 * (2 : ℝ) ^ ((d' : ℝ) - (hd : ℝ) / 2) := by rw [hpow]
    rw [hfib]
    calc (∑ hd ∈ Finset.Icc h₀ d', _)
        ≤ 4 * ∑ hd ∈ Finset.Icc h₀ d', (2 : ℝ) ^ ((d' : ℝ) - (hd : ℝ) / 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hlayer
      _ ≤ 4 * ((2 : ℝ) ^ ((Δ : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) * 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hshift : (∑ hd ∈ Finset.Icc h₀ d', (2 : ℝ) ^ ((d' : ℝ) - (hd : ℝ) / 2)) =
              (2 : ℝ) ^ ((d' : ℝ) - (h₀ : ℝ) / 2) *
                ∑ t ∈ Finset.range (d' + 1 - h₀), ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun hd _ => hd - h₀) ?_ ?_ ?_ ?_
            · intro hd hhd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hhd; exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb hab; have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
            · intro t ht; have := Finset.mem_range.mp ht; exact ⟨h₀ + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro hd hhd
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; rw [Nat.cast_sub (Finset.mem_Icc.mp hhd).1]; ring
          have hexp : (2 : ℝ) ^ ((d' : ℝ) - (h₀ : ℝ) / 2) =
              (2 : ℝ) ^ ((Δ : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
            have h' : ((h₀ + m + Δ : ℕ) : ℝ) = ((2 * d' : ℕ) : ℝ) := by exact_mod_cast (by omega : h₀ + m + Δ = 2 * d')
            push_cast at h'; linarith
          rw [hshift, hexp]
          exact mul_le_mul_of_nonneg_left (geom_sum_inv_sqrt2_le_four _) (by positivity)
      _ = 16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by ring

/-! ## 3. Master `Q(0)`-weighted two-term bound (factored into 3 strata) -/

private lemma innerF1_trivial_bound
    (s m d : ℕ) (hd : d < m) (h : Fin (2 * s) → (ZMod 2)[X])
    (w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ) (hw : ∀ F₁ R c, |w F₁ R c| ≤ 1)
    (F₁ : Polynomial.degreeLT (ZMod 2) (d + 1)) :
    |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
      ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
        w F₁.1 R.1 (Q.1.coeff 0) *
          ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ m := by
  have hF₁deg : F₁.1.natDegree ≤ d := by
    have := natDegree_lt_of_mem_degreeLT (by omega) F₁.2; omega
  calc _ ≤ ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
            |w F₁.1 R.1 (Q.1.coeff 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
          ∑ _Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree), (1 : ℝ) := by
        refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun Q _ => ?_
        rw [abs_mul]
        have hmu1 : |((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤ 1 := by
          have hZ : |∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2)| ≤ 1 := by
            rw [Finset.abs_prod]
            calc (∏ j : Fin (2 * s), |Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2)|)
                ≤ ∏ _j : Fin (2 * s), (1 : ℤ) :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
                    by_cases hsq : Squarefree (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2)
                    · rw [Part7.mu_eq_pow_factors _ hsq]; simp
                    · rw [Part7.mu_of_not_squarefree _ hsq]; simp
              _ = 1 := by simp
          rw [← Int.cast_abs]; exact_mod_cast hZ
        exact (mul_le_mul (hw F₁.1 R.1 (Q.1.coeff 0)) hmu1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    _ = (2 : ℝ) ^ m := by
        simp only [Finset.sum_const, Finset.card_univ, card_degreeLT_zmod2, nsmul_eq_mul, mul_one]
        push_cast; rw [← pow_add, show F₁.1.natDegree + (m - F₁.1.natDegree) = m by omega]

open Classical in
/-- Good-bulk degree-`d'` layer bound for `master_2s_q0_weighted_two_term_bound`. -/
private lemma master_good_layer_bound
    (s m d d' : ℕ) (hs : 1 ≤ s) (hd : d < m) (hd'_le : d' ≤ d)
    (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h)
    (w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ) (hw : ∀ F₁ R c, |w F₁ R c| ≤ 1) :
    let D := (m + Part23a1.Hmax h + 1) / 2
    let Δ := (Part23a1.shiftDelta h).natDegree
    let S_d' := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
      (fun F₁ => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ (Part23a1.M0 h F₁.1).natDegree ∧
        F₁.1.natDegree = d')
    (∑ F₁ ∈ S_d',
      |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
          w F₁.1 R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)|) ≤
      (2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
        (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
        (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2) *
        ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (d - d') := by
  set D := (m + Part23a1.Hmax h + 1) / 2
  set Δ := (Part23a1.shiftDelta h).natDegree
  set S_d' := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
    (fun F₁ => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ (Part23a1.M0 h F₁.1).natDegree ∧
      F₁.1.natDegree = d')
  have hptF1 : ∀ F₁ ∈ S_d',
      |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
          w F₁.1 R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
      2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) *
        (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁.1).card *
        (2 : ℝ) ^ ((d' : ℝ) + ((m - d' : ℕ) : ℝ) / 2) := by
    intro F₁ hF₁
    have ⟨hne', hD_le', hM0', hdeg'⟩ := (Finset.mem_filter.mp hF₁).2
    have hfb := (Finset.abs_sum_le_sum_abs _ _).trans
      (good_fibre_2s_sum_bound s m hs h hinj F₁.1 hne' (by omega) (by omega) (by omega) hM0' (w F₁.1) (hw F₁.1))
    refine hfb.trans_eq ?_; rw [hdeg']
  let emb : {F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) // F₁ ∈ S_d'} → Part7.MonicDeg d' :=
    fun ⟨F₁, hF₁⟩ => ⟨F₁.1, Part17a.monic_of_ne_zero (Finset.mem_filter.mp hF₁).2.1,
      (Finset.mem_filter.mp hF₁).2.2.2.2⟩
  have hemb_inj : Function.Injective emb := fun a b h => by
    have hv : a.1.1 = b.1.1 := congrArg (fun x : Part7.MonicDeg d' => x.1) h
    exact Subtype.ext (Subtype.ext hv)
  have hdiv_sum : (∑ F₁ ∈ S_d', (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁.1).card) ≤
      Real.exp (Real.sqrt (6 * (s : ℝ)) - 1) * ((d' + 1 : ℕ) : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
        (2 : ℝ) ^ d' := by
    have hA1 : (1 : ℝ) ≤ Real.sqrt (6 * (s : ℝ)) := by
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      exact Real.one_le_sqrt.mpr (by linarith)
    calc (∑ F₁ ∈ S_d', (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁.1).card)
        = ∑ x : {F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) // F₁ ∈ S_d'},
            (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp (emb x).1).card :=
          (Finset.sum_coe_sort S_d' (fun F₁ => (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁.1).card)).symm
      _ = ∑ G ∈ Finset.univ.image emb,
            (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp G.1).card :=
          (Finset.sum_image (f := fun G : Part7.MonicDeg d' =>
            (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp G.1).card)
            (fun _ _ _ _ h => hemb_inj h)).symm
      _ ≤ ∑ G : Part7.MonicDeg d',
            (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp G.1).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ ≤ _ := Part23a3.sum_rpow_omega_monicDeg hA1 d'
  have hpow_d' : ((d' + 1 : ℕ) : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) ≤
      (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) := by
    have hexp_nn : 0 ≤ Real.sqrt (6 * (s : ℝ)) - 1 := by
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ 6 * (s : ℝ))]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : d' + 1 ≤ m)) hexp_nn
  have hpow2 : (2 : ℝ) ^ d' * (2 : ℝ) ^ ((d' : ℝ) + ((m - d' : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2) *
        ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (d - d') := by
    rw [← Real.rpow_natCast (2 : ℝ) d', ← Real.rpow_natCast (2 : ℝ) (m + d + 1),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 : ℝ) / 2)) (d - d'),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub (by omega : d' ≤ m), Nat.cast_sub (by omega : d ≤ m), Nat.cast_sub hd'_le]
    push_cast; linarith
  calc (∑ F₁ ∈ S_d', _)
      ≤ ∑ F₁ ∈ S_d', (2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) *
          (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁.1).card *
          (2 : ℝ) ^ ((d' : ℝ) + ((m - d' : ℕ) : ℝ) / 2)) := Finset.sum_le_sum hptF1
    _ = 2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) *
          (2 : ℝ) ^ ((d' : ℝ) + ((m - d' : ℕ) : ℝ) / 2) *
          (∑ F₁ ∈ S_d', (Real.sqrt (6 * (s : ℝ))) ^ (Part17a.irredSupp F₁.1).card) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) *
          (2 : ℝ) ^ ((d' : ℝ) + ((m - d' : ℕ) : ℝ) / 2) *
          (Real.exp (Real.sqrt (6 * (s : ℝ)) - 1) * (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
            (2 : ℝ) ^ d') := by
        refine mul_le_mul_of_nonneg_left (hdiv_sum.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_d' (by positivity)) (by positivity)
    _ = (2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
          (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
          ((2 : ℝ) ^ d' * (2 : ℝ) ^ ((d' : ℝ) + ((m - d' : ℕ) : ℝ) / 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans_eq (by ring)

open Classical in
/-- Squarefull-heavy tail cardinality across all degrees `0 ≤ d' ≤ d`. -/
private lemma master_sqfull_card_bound
    {L : ℕ} (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) (m d : ℕ) (hd : d < m) :
    let D := (m + Part23a1.Hmax h + 1) / 2
    (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
        (fun F₁ => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree ∧
          (Part23a1.M0 h F₁.1).natDegree < m - F₁.1.natDegree)).card : ℝ) ≤
      16 * (2 : ℝ) ^ (((Part23a1.shiftDelta h).natDegree : ℝ) / 2) *
        (m : ℝ) ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  dsimp only
  set D := (m + Part23a1.Hmax h + 1) / 2
  set Δ := (Part23a1.shiftDelta h).natDegree
  set P_sqf := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
    (fun F₁ => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree ∧ (Part23a1.M0 h F₁.1).natDegree < m - F₁.1.natDegree)
  have hfib : (P_sqf.card : ℝ) = ∑ d' ∈ Finset.range (d + 1),
      ((P_sqf.filter (fun F₁ => F₁.1.natDegree = d')).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    exact Finset.card_eq_sum_card_fiberwise fun F₁ _ =>
      Finset.mem_range.mpr (natDegree_lt_of_mem_degreeLT (by omega) F₁.2)
  rw [hfib]
  have hlayer : ∀ d' ∈ Finset.range (d + 1),
      ((P_sqf.filter (fun F₁ => F₁.1.natDegree = d')).card : ℝ) ≤
        16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    intro d' hd'
    let emb : {F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) // F₁ ∈ P_sqf.filter (fun F₁ => F₁.1.natDegree = d')} →
        {G : Part7.MonicDeg d' // (Part23a1.M0 h G.1).natDegree < m - d'} := fun ⟨F₁, hF₁⟩ =>
      have hm1' := (Finset.mem_filter.mp hF₁).1
      have hdeg' : F₁.1.natDegree = d' := (Finset.mem_filter.mp hF₁).2
      have hne' : F₁.1 ≠ 0 := (Finset.mem_filter.mp hm1').2.1
      have hlt' : (Part23a1.M0 h F₁.1).natDegree < m - d' := hdeg' ▸ (Finset.mem_filter.mp hm1').2.2.2
      ⟨⟨F₁.1, Part17a.monic_of_ne_zero hne', hdeg'⟩, hlt'⟩
    have hle1 : (P_sqf.filter (fun F₁ => F₁.1.natDegree = d')).card ≤
        ((Finset.univ : Finset (Part7.MonicDeg d')).filter
          (fun G => (Part23a1.M0 h G.1).natDegree < m - d')).card := by
      have h := Fintype.card_le_of_injective emb (fun a b h => by
        have hv : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) h
        exact Subtype.ext (Subtype.ext hv))
      rwa [Fintype.card_coe, Fintype.card_subtype] at h
    have hle2 := (Nat.cast_le (α := ℝ).mpr hle1).trans (sqfull_heavy_tail_count_bound h hinj m d')
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hnn : 0 ≤ 16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
    nlinarith
  calc (∑ d' ∈ Finset.range (d + 1), _)
      ≤ ∑ _d' ∈ Finset.range (d + 1), (16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
        Finset.sum_le_sum hlayer
    _ = ((d + 1 : ℕ) : ℝ) * (16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
        simp [Finset.sum_const]
    _ ≤ (m : ℝ) * (16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d + 1 ≤ m)) (by positivity)
    _ = 16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by ring

/-- **Master `Q(0)`-weighted two-term bound on `F_{m, d}(𝔽₂)`**:
for every `s ≥ 1`, injective `h : Fin (2 * s) → (ZMod 2)[X]`, `0 ≤ d < m`, and ANY weight
`w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ` bounded by `|w F₁ R c| ≤ 1`:
```
2^{-(m+d+1)} |∑_{F₁, R, Q} w F₁ R (Q(0)) ∏_{j=1}^{2s} μ(F_Q + h_j²)|
  ≤ C₁(h) · m² · 2^{-(d - m/2)} + C₂(h, s) · m^{√(6s) - 1} · 2^{-(m - d)/2}.
``` -/
theorem master_2s_q0_weighted_two_term_bound
    (s m d : ℕ) (hs : 1 ≤ s) (hd : d < m)
    (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h)
    (w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ) (hw : ∀ F₁ R c, |w F₁ R c| ≤ 1) :
    (1 / (2 : ℝ) ^ (m + d + 1)) *
      |∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
        ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
            w F₁.1 R.1 (Q.1.coeff 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
      ((2 : ℝ) ^ ((Part23a1.Hmax h : ℝ) / 2) + 8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h).natDegree : ℝ) / 2)) *
        (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) +
      (4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h).natDegree : ℝ) / 2) *
        Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
        (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2) := by
  classical
  set D := (m + Part23a1.Hmax h + 1) / 2
  set Δ := (Part23a1.shiftDelta h).natDegree
  let innerF1 : Polynomial.degreeLT (ZMod 2) (d + 1) → ℝ := fun F₁ =>
    ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
      ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
        w F₁.1 R.1 (Q.1.coeff 0) *
          ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)
  set P_low := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
    (fun F₁ => F₁.1 = 0 ∨ F₁.1.natDegree < D)
  set P_sqf := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
    (fun F₁ => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree ∧ (Part23a1.M0 h F₁.1).natDegree < m - F₁.1.natDegree)
  set P_good := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
    (fun F₁ => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ (Part23a1.M0 h F₁.1).natDegree)
  have hsum_abs_split : |∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1), innerF1 F₁| ≤
      (∑ F₁ ∈ P_low, |innerF1 F₁|) + (∑ F₁ ∈ P_sqf, |innerF1 F₁|) + (∑ F₁ ∈ P_good, |innerF1 F₁|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) => F₁.1 = 0 ∨ F₁.1.natDegree < D)
      (fun F₁ => |innerF1 F₁|)).symm
    have h2 : Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) => ¬ (F₁.1 = 0 ∨ F₁.1.natDegree < D)) =
        P_sqf ∪ P_good := by
      ext F₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, P_sqf, P_good]
      constructor
      · intro hnot
        have hne : F₁.1 ≠ 0 := fun h0 => hnot (Or.inl h0)
        by_cases hM : (Part23a1.M0 h F₁.1).natDegree < m - F₁.1.natDegree
        · exact Or.inl ⟨hne, by omega, hM⟩
        · exact Or.inr ⟨hne, by omega, by omega⟩
      · rintro (⟨hne, hge, _⟩ | ⟨hne, hge, _⟩) <;> rintro (h0 | hlt) <;> [exact hne h0; omega; exact hne h0; omega]
    have hdisj : Disjoint P_sqf P_good := Finset.disjoint_left.mpr fun F₁ h1' h2' => by
      have := (Finset.mem_filter.mp h1').2.2.2; have := (Finset.mem_filter.mp h2').2.2.2; omega
    rw [h1, h2, Finset.sum_union hdisj, add_assoc]
  have hLow : (∑ F₁ ∈ P_low, |innerF1 F₁|) ≤
      (2 : ℝ) ^ ((Part23a1.Hmax h : ℝ) / 2) * (m : ℝ) ^ 2 *
        (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) := by
    have hcard : P_low.card ≤ 2 ^ D := by
      let emb : {F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) // F₁ ∈ P_low} →
          Polynomial.degreeLT (ZMod 2) D := fun ⟨F₁, hF₁⟩ =>
        ⟨F₁.1, by
          rcases (Finset.mem_filter.mp hF₁).2 with h0 | hlt
          · rw [h0]; exact Submodule.zero_mem _
          · exact mem_degreeLT_of_natDegree_lt hlt⟩
      have h1 := Fintype.card_le_of_injective emb (fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : Polynomial.degreeLT (ZMod 2) D => x.1) h)))
      rwa [Fintype.card_coe, card_degreeLT_zmod2] at h1
    have hD_le : (D : ℝ) ≤ ((m : ℝ) + (Part23a1.Hmax h : ℝ)) / 2 + 1 := by
      have h' : ((2 * D : ℕ) : ℝ) ≤ ((m + Part23a1.Hmax h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_le _ 2
      push_cast at h'; linarith
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    calc (∑ F₁ ∈ P_low, |innerF1 F₁|)
        ≤ (P_low.card : ℝ) * (2 : ℝ) ^ m := by
          calc _ ≤ ∑ _F₁ ∈ P_low, (2 : ℝ) ^ m := Finset.sum_le_sum fun F₁ _ => innerF1_trivial_bound s m d hd h w hw F₁
            _ = _ := by simp [Finset.sum_const]
      _ ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ (2 : ℝ) ^ ((Part23a1.Hmax h : ℝ) / 2) * (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) := by
          rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) (m + d + 1),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; push_cast; linarith
      _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_left hm2 (by positivity :
            0 ≤ (2 : ℝ) ^ ((Part23a1.Hmax h : ℝ) / 2) * (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)))
          linarith
  have hSqf : (∑ F₁ ∈ P_sqf, |innerF1 F₁|) ≤
      8 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) ^ 2 *
        (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) := by
    calc (∑ F₁ ∈ P_sqf, |innerF1 F₁|)
        ≤ (P_sqf.card : ℝ) * (2 : ℝ) ^ m := by
          calc _ ≤ ∑ _F₁ ∈ P_sqf, (2 : ℝ) ^ m := Finset.sum_le_sum fun F₁ _ => innerF1_trivial_bound s m d hd h w hw F₁
            _ = _ := by simp [Finset.sum_const]
      _ ≤ (16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (master_sqfull_card_bound h hinj m d hd) (by positivity)
      _ = _ := by
          have hpow : (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ m * 2 =
              (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) := by
            rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast (2 : ℝ) (m + d + 1),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (2 : ℝ) ^ ((m : ℝ) / 2 + (m : ℝ)) * 2 = (2 : ℝ) ^ ((m : ℝ) / 2 + (m : ℝ)) * (2 : ℝ) ^ (1 : ℝ) by
                rw [Real.rpow_one], ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          calc (16 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) * (2 : ℝ) ^ m
              = 8 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * (m : ℝ) ^ 2 * ((2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ m * 2) := by ring
            _ = _ := by rw [hpow]; ring
  have hGood : (∑ F₁ ∈ P_good, |innerF1 F₁|) ≤
      (4 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
        (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
        (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2) := by
    have hfib : (∑ F₁ ∈ P_good, |innerF1 F₁|) = ∑ d' ∈ Finset.range (d + 1),
        ∑ F₁ ∈ P_good.filter (fun F₁ => F₁.1.natDegree = d'), |innerF1 F₁| :=
      (Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1))
        (g := fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) => F₁.1.natDegree)
        (fun F₁ _ => Finset.mem_range.mpr (natDegree_lt_of_mem_degreeLT (by omega) F₁.2)) _).symm
    rw [hfib]
    have hlayer : ∀ d' ∈ Finset.range (d + 1),
        (∑ F₁ ∈ P_good.filter (fun F₁ => F₁.1.natDegree = d'), |innerF1 F₁|) ≤
          (2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
            (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
            (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2) *
            ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (d - d') := fun d' hd' => by
      have hfilt : P_good.filter (fun F₁ => F₁.1.natDegree = d') =
          (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
            (fun F₁ => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree ∧
              m - F₁.1.natDegree ≤ (Part23a1.M0 h F₁.1).natDegree ∧ F₁.1.natDegree = d') := by
        ext F₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_good]; tauto
      rw [hfilt]
      exact master_good_layer_bound s m d d' hs hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')) h hinj w hw
    calc (∑ d' ∈ Finset.range (d + 1), _)
        ≤ (2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
            (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
            (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2) *
            (∑ d' ∈ Finset.range (d + 1), ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (d - d')) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hlayer
      _ ≤ (2 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
            (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
            (2 : ℝ) ^ (m + d + 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hrev : (∑ d' ∈ Finset.range (d + 1), ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ (d - d')) =
              ∑ t ∈ Finset.range (d + 1), ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ t := by
            refine Finset.sum_bij (fun d' _ => d - d')
              (fun d' hd' => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd'; omega))
              (fun a ha b hb hab => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
              (fun t ht => ⟨d - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
                by have := Finset.mem_range.mp ht; omega⟩)
              (fun _ _ => rfl)
          rw [hrev]; exact geom_sum_two_neg_three_halves_le_two (d + 1)
      _ = _ := by ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + d + 1) := by positivity
  have hcomb : |∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1), innerF1 F₁| ≤
      (2 : ℝ) ^ (m + d + 1) *
        (((2 : ℝ) ^ ((Part23a1.Hmax h : ℝ) / 2) + 8 * (2 : ℝ) ^ ((Δ : ℝ) / 2)) *
          (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) +
        (4 * Real.sqrt 2 * (2 : ℝ) ^ ((Δ : ℝ) / 2) * Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)) *
          (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-((m - d : ℕ) : ℝ) / 2)) := by
    calc _ ≤ _ := hsum_abs_split
      _ ≤ _ := add_le_add (add_le_add hLow hSqf) hGood
      _ = _ := by ring
  calc (1 / (2 : ℝ) ^ (m + d + 1)) * |∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1), innerF1 F₁|
      ≤ (1 / (2 : ℝ) ^ (m + d + 1)) * ((2 : ℝ) ^ (m + d + 1) * _) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = _ := by field_simp [hpos.ne']

end Char2Chowla.Part23b1
