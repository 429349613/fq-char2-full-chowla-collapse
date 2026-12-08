/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24a1CubicAnnihilation

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25b1: Discrete Boolean ANF Degree & Difference-Step Descent

Formalizes the Crown Jewel B Boolean-derivative foundation polymorphically over any
additive commutative group `V`:
1. `ANFDegreeLe D Φ`: `(D + 1)`-fold discrete Boolean derivative vanishes identically.
2. `anf_diff_step_decreases_deg`: one difference step `x ↦ Φ (x + δ) - Φ x` lowers degree by `1`.
3. `anf_deg_zero_eq_const`: degree-`0` functions are constant.
4. `anf_comp_addHom`: composition with any `AddMonoidHom` preserves `ANFDegreeLe D`.
5. `polyMonomial_anfDegree_le_popcount`: additive polynomial phases `F ↦ ℓ (F ^ d)` satisfy
   `ANFDegreeLe (binWeight d)` (binary Hamming weight of `d`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part25b1

open Polynomial Finset
open scoped Classical

/-! ## §1. Discrete Boolean ANF Degree (`ANFDegreeLe`) -/

/-- Discrete `(D + 1)`-fold Boolean derivative vanishes identically (`deg_{𝔽₂}(Φ) ≤ D`). -/
def ANFDegreeLe {V : Type*} [AddCommGroup V] (D : ℕ) (Φ : V → ZMod 2) : Prop :=
  ∀ (ds : Fin (D + 1) → V) (x : V),
    (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ i, if ε i then ds i else 0)) = 0

/-- Equivalences splitting `Fin (n + 1) → Bool` on the last coordinate. -/
private def finBoolSuccEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun ε := (fun i => ε i.castSucc, ε (Fin.last n))
  invFun p := Fin.snoc (α := fun _ => Bool) p.1 p.2
  left_inv ε := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext i
    · simp
    · simp

private theorem sum_fin_snoc_bool {V : Type*} [AddCommGroup V] {n : ℕ}
    (ds : Fin n → V) (δ : V) (ε : Fin n → Bool) (b : Bool) :
    (∑ i : Fin (n + 1), if Fin.snoc (α := fun _ => Bool) ε b i then Fin.snoc (α := fun _ => V) ds δ i else 0) =
      (∑ i : Fin n, if ε i then ds i else 0) + (if b then δ else 0) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_); simp
  · simp

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b) + b := by ring
      _ = b := by rw [h, zero_add]
  · rintro rfl; exact CharTwo.add_self_eq_zero a

/-- One difference step `x ↦ Φ (x + δ) - Φ x` decreases ANF degree by `1`. -/
theorem anf_diff_step_decreases_deg {V : Type*} [AddCommGroup V] {D : ℕ} {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLe (D + 1) Φ) (δ : V) :
    ANFDegreeLe D (fun x => Φ (x + δ) - Φ x) := by
  intro ds x
  have h := hΦ (Fin.snoc (α := fun _ => V) ds δ) x
  rw [← Equiv.sum_comp (finBoolSuccEquiv (D + 1)).symm] at h
  have h1 : (∑ p : (Fin (D + 1) → Bool) × Bool,
      Φ (x + ∑ i, if (finBoolSuccEquiv (D + 1)).symm p i then Fin.snoc (α := fun _ => V) ds δ i else 0)) =
      ∑ ε : Fin (D + 1) → Bool, ∑ b : Bool,
        Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun b _ => ?_))
    congr 2; exact sum_fin_snoc_bool ds δ ε b
  rw [h1] at h
  have hpair : ∀ ε : Fin (D + 1) → Bool,
      (∑ b : Bool, Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0))) =
        Φ (x + (∑ i : Fin (D + 1), if ε i then ds i else 0) + δ) -
          Φ (x + ∑ i : Fin (D + 1), if ε i then ds i else 0) := fun ε => by
    rw [Fintype.sum_bool, zmod2_sub_eq_add]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, add_assoc]
  simpa only [hpair] using h

/-- Monotonicity of `ANFDegreeLe`: `D₁ ≤ D₂ → ANFDegreeLe D₁ Φ → ANFDegreeLe D₂ Φ`. -/
theorem anf_mono {V : Type*} [AddCommGroup V] {D₁ D₂ : ℕ} {Φ : V → ZMod 2}
    (hle : D₁ ≤ D₂) (hΦ : ANFDegreeLe D₁ Φ) : ANFDegreeLe D₂ Φ := by
  induction hle with
  | refl => exact hΦ
  | @step m _ ih =>
    intro ds x
    rw [← Equiv.sum_comp (finBoolSuccEquiv (m + 1)).symm, Fintype.sum_prod_type]
    have hsplit : ∀ b : Bool,
        (∑ ε : Fin (m + 1) → Bool,
          Φ (x + ∑ i : Fin (m + 2), if (finBoolSuccEquiv (m + 1)).symm (ε, b) i then ds i else 0)) = 0 := fun b => by
      have hrew : ∀ ε : Fin (m + 1) → Bool,
          x + (∑ i : Fin (m + 2), if (finBoolSuccEquiv (m + 1)).symm (ε, b) i then ds i else 0) =
            (x + if b then ds (Fin.last (m + 1)) else 0) +
              ∑ i : Fin (m + 1), if ε i then ds i.castSucc else 0 := fun ε => by
        change x + (∑ i : Fin (m + 2), if Fin.snoc (α := fun _ => Bool) ε b i then ds i else 0) = _
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; abel
      simp_rw [hrew]; exact ih (fun i => ds i.castSucc) _
    rw [Finset.sum_comm, Fintype.sum_bool, hsplit true, hsplit false, add_zero]

/-- Degree-`0` Boolean functions are identically constant. -/
theorem anf_deg_zero_eq_const {V : Type*} [AddCommGroup V] {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLe 0 Φ) : ∀ x : V, Φ x = Φ 0 := by
  intro x
  have h := hΦ (fun _ => x) 0
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool] at h
  simp only [hfin, Equiv.coe_fn_symm_mk] at h
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  simp only [↓reduceIte, Bool.false_eq_true, zero_add, add_zero] at h
  exact (zmod2_add_eq_zero_iff (Φ x) (Φ 0)).mp h

/-- Composition with any `AddMonoidHom` preserves `ANFDegreeLe D`. -/
theorem anf_comp_addHom {V W : Type*} [AddCommGroup V] [AddCommGroup W] {D : ℕ}
    (T : V →+ W) {Φ : W → ZMod 2} (hΦ : ANFDegreeLe D Φ) : ANFDegreeLe D (Φ ∘ T) := by
  intro ds x
  have h := hΦ (fun i => T (ds i)) (T x)
  have hrew : ∀ ε : Fin (D + 1) → Bool,
      T (x + ∑ i, if ε i then ds i else 0) = T x + ∑ i, if ε i then T (ds i) else 0 := fun ε => by
    rw [map_add, map_sum]
    congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  simpa only [Function.comp_apply, hrew] using h

/-- Translation invariance of `ANFDegreeLe D`. -/
theorem anf_comp_add_const {V : Type*} [AddCommGroup V] {D : ℕ} {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLe D Φ) (c : V) : ANFDegreeLe D (fun x => Φ (x + c)) := by
  intro ds x
  have hrew : ∀ ε : Fin (D + 1) → Bool,
      x + (∑ i, if ε i then ds i else 0) + c = (x + c) + ∑ i, if ε i then ds i else 0 := fun _ => by abel
  simp_rw [hrew]; exact hΦ ds (x + c)

/-- Constants have ANF degree `0`. -/
theorem anf_const {V : Type*} [AddCommGroup V] (c : ZMod 2) : ANFDegreeLe 0 (fun _ : V => c) := by
  intro _ _
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool]
  fin_cases c <;> rfl

/-- Sums preserve `ANFDegreeLe D`. -/
theorem anf_add {V : Type*} [AddCommGroup V] {D : ℕ} {Φ Ψ : V → ZMod 2}
    (hΦ : ANFDegreeLe D Φ) (hΨ : ANFDegreeLe D Ψ) : ANFDegreeLe D (fun x => Φ x + Ψ x) := by
  intro ds x; rw [Finset.sum_add_distrib, hΦ ds x, hΨ ds x, add_zero]

/-- Any `AddMonoidHom V (ZMod 2)` has ANF degree `≤ 1`. -/
theorem anf_addHom {V : Type*} [AddCommGroup V] (ℓ : V →+ ZMod 2) : ANFDegreeLe 1 ℓ := by
  intro ds x
  have hstep : ∀ ε : Fin 2 → Bool,
      ℓ (x + ∑ i, if ε i then ds i else 0) =
        ℓ x + (if ε 0 then ℓ (ds 0) else 0) + (if ε 1 then ℓ (ds 1) else 0) := fun ε => by
    rw [map_add, Fin.sum_univ_two, map_add]
    have h0 : ℓ (if ε 0 then ds 0 else 0) = if ε 0 then ℓ (ds 0) else 0 := by split_ifs <;> simp
    have h1 : ℓ (if ε 1 then ds 1 else 0) = if ε 1 then ℓ (ds 1) else 0 := by split_ifs <;> simp
    rw [h0, h1, add_assoc]
  simp_rw [hstep]
  let heq : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f => (f 0, f 1),
      invFun := fun p i => if i = 0 then p.1 else p.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  simp only [heq, Equiv.coe_fn_symm_mk, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    Fin.isValue, one_ne_zero, add_zero]
  generalize ℓ x = ha; generalize ℓ (ds 0) = hb; generalize ℓ (ds 1) = hc
  fin_cases ha <;> fin_cases hb <;> fin_cases hc <;> rfl

/-! ## §2. Binary-Weight ANF Degree Bound for Polynomial Monomials -/

/-- Binary Hamming weight (popcount) of a natural number `d`. -/
def binWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + binWeight ((n + 1) / 2)

theorem binWeight_zero : binWeight 0 = 0 := by simp [binWeight]

theorem binWeight_two_mul (k : ℕ) : binWeight (2 * k) = binWeight k := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, binWeight]
    have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, zero_add]

theorem binWeight_two_mul_add_one (k : ℕ) : binWeight (2 * k + 1) = binWeight k + 1 := by
  rw [binWeight]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv, add_comm]

theorem binWeight_le (d : ℕ) : binWeight d ≤ d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [binWeight]
    | succ m =>
      rw [binWeight]
      have hsub := ih ((m + 1) / 2) (by omega)
      omega

/-- Sum of a function over `Fin (m + 1) → Bool` vanishes in char `2` if it is independent of some coordinate `k`. -/
private theorem sum_bool_eq_zero_of_indep {R : Type*} [CommRing R] [CharP R 2] {m : ℕ}
    (g : (Fin (m + 1) → Bool) → R) (k : Fin (m + 1))
    (hindep : ∀ ε : Fin (m + 1) → Bool, g (Function.update ε k (!(ε k))) = g ε) :
    (∑ ε : Fin (m + 1) → Bool, g ε) = 0 := by
  set S0 := (Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun ε => ε k = false)
  set S1 := (Finset.univ : Finset (Fin (m + 1) → Bool)).filter (fun ε => ε k = true)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr (fun ε h0 h1 => by
    have a := (Finset.mem_filter.mp h0).2; have b := (Finset.mem_filter.mp h1).2; rw [a] at b; cases b)
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext ε; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ε k <;> simp
  have hbij : (∑ ε ∈ S0, g ε) = ∑ ε ∈ S1, g ε := by
    refine Finset.sum_bij (fun ε _ => Function.update ε k true)
      (fun ε _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun ε₁ h1 ε₂ h2 heq => by
        funext j; by_cases hj : j = k
        · subst hj; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · have := congrFun heq j; simpa [Function.update, hj] using this)
      (fun ε h1 => ⟨Function.update ε k false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
        funext j; by_cases hj : j = k
        · subst hj; simp [(Finset.mem_filter.mp h1).2]
        · simp [Function.update, hj]⟩)
      (fun ε h0 => by
        have hk := (Finset.mem_filter.mp h0).2
        have hfl : Function.update ε k (!(ε k)) = Function.update ε k true := by rw [hk]; rfl
        rw [← hfl, hindep ε])
  rw [← hunion, Finset.sum_union hdisj, hbij]
  exact CharTwo.add_self_eq_zero _

/-- Any product of `m` additive maps into a char-`2` commutative ring has vanishing `(m + 1)`-fold difference. -/
private theorem prod_addHom_diff_eq_zero {V R : Type*} [AddCommGroup V] [CommRing R] [CharP R 2]
    {m : ℕ} (fs : Fin m → V →+ R) (ds : Fin (m + 1) → V) (x : V) :
    (∑ ε : Fin (m + 1) → Bool, ∏ j : Fin m, fs j (x + ∑ i, if ε i then ds i else 0)) = 0 := by
  let term : (Fin (m + 1) → Bool) → Fin m → Option (Fin (m + 1)) → R := fun ε j o =>
    match o with
    | none => fs j x
    | some i => if ε i then fs j (ds i) else 0
  have hexp : ∀ ε : Fin (m + 1) → Bool,
      (∏ j : Fin m, fs j (x + ∑ i, if ε i then ds i else 0)) =
        ∑ c : Fin m → Option (Fin (m + 1)), ∏ j : Fin m, term ε j (c j) := fun ε => by
    have hfac : ∀ j : Fin m, fs j (x + ∑ i, if ε i then ds i else 0) =
        ∑ o : Option (Fin (m + 1)), term ε j o := fun j => by
      rw [Fintype.sum_option, map_add, map_sum]
      congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [term]; split_ifs <;> simp
    simp_rw [hfac]; exact Fintype.prod_sum (fun j o => term ε j o)
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun c _ => ?_)
  have hex_k : ∃ k : Fin (m + 1), ∀ j : Fin m, c j ≠ some k := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun k : Fin (m + 1) => Classical.choose (hall k)) := by
      intro k₁ k₂ heq
      dsimp only at heq
      have h1 := Classical.choose_spec (hall k₁); have h2 := Classical.choose_spec (hall k₂)
      rw [heq] at h1; exact Option.some.inj (h1.symm.trans h2)
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle; omega
  obtain ⟨k, hk⟩ := hex_k
  refine sum_bool_eq_zero_of_indep _ k (fun ε => Finset.prod_congr rfl (fun j _ => ?_))
  cases hc : c j with
  | none => rfl
  | some i =>
    have hik : i ≠ k := fun h => hk j (by rw [hc, h])
    simp [term, Function.update, hik]

/-- Binary-exponent decomposition: `x ^ d` is a product of `binWeight d` Frobenius-power additive maps. -/
private theorem exists_frob_factors {R : Type*} [CommRing R] [CharP R 2] (d : ℕ) :
    ∃ fs : Fin (binWeight d) → R →+ R, ∀ x : R, x ^ d = ∏ j : Fin (binWeight d), fs j x := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨fun j => Fin.elim0 (Fin.cast binWeight_zero j), fun _ => by
        rw [pow_zero]; symm; exact Finset.prod_eq_one (fun j _ => Fin.elim0 (Fin.cast binWeight_zero j))⟩
    | succ m =>
      rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : m + 1 = 2 * k := by omega
        have hklt : k < m + 1 := by omega
        rw [h2k]
        obtain ⟨fs, hfs⟩ := ih k hklt
        have hbw : binWeight (2 * k) = binWeight k := binWeight_two_mul k
        let sqHom : R →+ R :=
          { toFun := fun y => y ^ 2, map_zero' := by simp, map_add' := fun a b => CharTwo.add_sq a b }
        refine ⟨fun j => sqHom.comp (fs (Fin.cast hbw j)), fun x => ?_⟩
        rw [show x ^ (2 * k) = (x ^ k) ^ 2 by rw [← pow_mul, mul_comm], hfs x, ← Finset.prod_pow]
        refine (Equiv.prod_comp (finCongr hbw) (fun j => (fs j x) ^ 2)).symm.trans ?_
        exact Finset.prod_congr rfl (fun _ _ => rfl)
      · have h2k1 : m + 1 = 2 * k + 1 := by omega
        have hklt : k < m + 1 := by omega
        rw [h2k1]
        obtain ⟨fs, hfs⟩ := ih k hklt
        have hbw : binWeight (2 * k + 1) = binWeight k + 1 := binWeight_two_mul_add_one k
        let sqHom : R →+ R :=
          { toFun := fun y => y ^ 2, map_zero' := by simp, map_add' := fun a b => CharTwo.add_sq a b }
        let fs' : Fin (binWeight k + 1) → R →+ R :=
          Fin.snoc (α := fun _ => R →+ R) (fun j => sqHom.comp (fs j)) (AddMonoidHom.id R)
        refine ⟨fun j => fs' (Fin.cast hbw j), fun x => ?_⟩
        rw [show x ^ (2 * k + 1) = (x ^ k) ^ 2 * x by rw [pow_succ, ← pow_mul, mul_comm k 2], hfs x, ← Finset.prod_pow]
        have hstep : (∏ j : Fin (binWeight k), fs j x ^ 2) * x = ∏ j : Fin (binWeight k + 1), fs' j x := by
          rw [Fin.prod_univ_castSucc]
          simp only [fs', Fin.snoc_castSucc, Fin.snoc_last, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, sqHom,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hstep]
        exact (Equiv.prod_comp (finCongr hbw) (fun j => fs' j x)).symm

/-- **Binary-weight ANF degree bound**: for any additive functional `ℓ : (ZMod 2)[X] →+ ZMod 2`
and any exponent `d : ℕ`, `F ↦ ℓ (F ^ d)` has Boolean ANF degree `≤ binWeight d`. -/
theorem polyMonomial_anfDegree_le_popcount (d : ℕ) (ℓ : (ZMod 2)[X] →+ ZMod 2) :
    ANFDegreeLe (binWeight d) (fun F => ℓ (F ^ d)) := by
  obtain ⟨fs, hfs⟩ := exists_frob_factors (R := (ZMod 2)[X]) d
  intro ds x
  simp_rw [hfs, ← map_sum]
  rw [prod_addHom_diff_eq_zero fs ds x, map_zero]

end Char2Chowla.Part25b1
