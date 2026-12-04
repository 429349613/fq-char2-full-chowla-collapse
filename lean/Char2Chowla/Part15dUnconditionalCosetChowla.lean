import Char2Chowla.Part1QuadraticCollapse
import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part15aMod8HenselAndInfCancel
import Char2Chowla.Part15bFinitePlaceEulerCollapse
import Char2Chowla.Part15cEulerFactorBridge
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset

namespace Char2Chowla.Part15d

/-!
# Part 15d: Unconditional `hcos`-free coset Chowla assembly

This module removes the `hcos` hypothesis of `Part7.theorem_1_3_i_zmod2_assembly` modulo the
single per-factor Euler identification packaged as `EulerFactorBridgeProp` (discharged by the
parallel Wave 94-A module `Part15c`).

* `EulerFactorBridgeProp` — the finite-place Euler-factor bridge for `polyRes (henselA F̃₀ F̃₁)
  (frobLift F̃₀ F̃₁)` modulo `8`.
* `exists_zmod2_sq_inv`, `polarWeightCan`, `polarHalfRank` — the canonical coprime-inverse polar
  weight and the symplectic half-rank.
* `polarBilin_alt`, `polarBilin_rank_eq_two_mul_halfRank` — the *unconditional* alternating rank
  parity for **all** weights `W`, including `W = 0`.
* `hcos_discharged_of_euler_bridge` — the `hcos` field, constructed from `Part15a` + `Part15b`.
* `theorem_1_3_i_zmod2_no_hcos_of_euler_bridge` — the `hcos`-free headline assembly.
* `two_pow_sub_halfRank_eq_sqrt`, `theorem_1_3_i_zmod2_sqrt_kernel_bound_of_euler_bridge` — the
  Dickson radical-size rewrite of the bound.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

/-! ## 0. Characteristic-`2` and lift helpers -/

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact h c

private lemma zmod2_two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)

/-- In characteristic `2`, `(p + q)² = p² + q²` in `(ZMod 2)[X]`. -/
private lemma char2_add_sq_poly' (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h : (p + q) ^ 2 = p ^ 2 + q ^ 2 + (2 : (ZMod 2)[X]) * (p * q) := by ring
  rw [h, zmod2_two_eq_zero_poly, zero_mul, add_zero]

/-- Over `ZMod 2` every nonzero polynomial is monic. -/
private lemma zmod2_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rcases zmod2_eq_zero_or_one p.leadingCoeff with h | h
  · exact absurd h hne
  · exact h

private lemma mem_degreeLT_of_natDegree_lt {k : ℕ} {p : (ZMod 2)[X]} (h : p.natDegree < k) :
    p ∈ Polynomial.degreeLT (ZMod 2) k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma liftZMod2'_coeff' (p : (ZMod 2)[X]) (k : ℕ) :
    (Part15b.liftZMod2' p).coeff k = ((p.coeff k).val : ℤ) := by
  unfold Part15b.liftZMod2'
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    simp only [ZMod.val_zero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]

private lemma liftZMod2'_map' (p : (ZMod 2)[X]) :
    (Part15b.liftZMod2' p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [Polynomial.coeff_map, liftZMod2'_coeff']
  change (((p.coeff k).val : ℤ) : ZMod 2) = p.coeff k
  exact ZMod.natCast_zmod_val (p.coeff k)

private lemma liftZMod2'_natDegree_le' (p : (ZMod 2)[X]) :
    (Part15b.liftZMod2' p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZMod2'_coeff']
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h0]
  simp

private lemma liftZMod2'_natDegree' (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Part15b.liftZMod2' p).natDegree = p.natDegree := by
  apply le_antisymm (liftZMod2'_natDegree_le' p)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [liftZMod2'_coeff', Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

private lemma liftZMod2'_monic' (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Part15b.liftZMod2' p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftZMod2'_coeff',
    liftZMod2'_natDegree' p hpm, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

/-! ## 1. The Euler-factor bridge interface -/

/-- **The per-factor finite-place Euler bridge.**  For monic integer lifts `F₀`, `F₁` reducing
modulo `2` to `R + G₁ · q` and `G₁`, and a `G₁²`-coprime inverse `V` of `R`, the mod-`8`
resultant of the Hensel factor against the Frobenius-split lift is `1` or `5` according to the
finite-place cubic invariant `finTrace G₁ R V q`.

This is the exact statement of `Part15c.finite_place_euler_factor_bridge`, packaged as a
`Prop`-valued definition so that `Part15c` discharges it in one line.  (The contract writes the
integer lifts as `F̃₀`, `F̃₁`; `F̃` is not a legal Lean identifier, so the binders are
alpha-renamed to `F₀`, `F₁` and the mod-`2` factor to `G₁` — the resulting term is identical.) -/
def EulerFactorBridgeProp : Prop :=
  ∀ (F₀ F₁ : ℤ[X]) (G₁ R q V : (ZMod 2)[X]),
    F₀.Monic → F₁.Monic → G₁.Monic → 1 ≤ G₁.natDegree →
    F₁.map (Int.castRingHom (ZMod 2)) = G₁ →
    F₀.map (Int.castRingHom (ZMod 2)) = R + G₁ * q →
    IsCoprime R G₁ → G₁ ^ 2 ∣ R * V - 1 →
    ((Part10.polyRes (Part15b.henselA F₀ F₁) (Part15b.frobLift F₀ F₁) : ℤ) : ZMod 8) =
      if Part15b.finTrace G₁ R V q = 0 then 1 else 5

/-! ## 2. Canonical coprime-inverse polar weight and symplectic half-rank -/

/-- A `G₁²`-inverse of `R` exists whenever `R` is coprime to `G₁`. -/
theorem exists_zmod2_sq_inv (F₁ R : (ZMod 2)[X]) (hcop : IsCoprime R F₁) :
    ∃ V : (ZMod 2)[X], F₁ ^ 2 ∣ R * V - 1 := by
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := 2)
  exact ⟨u, -v, by linear_combination huv⟩

open Classical in
/-- The canonical polar weight `(F₁')² · (V_R + V_{R+h₀})`, built from `Classical.choose` on
`exists_zmod2_sq_inv`; it is `0` off the coprime locus. -/
noncomputable def polarWeightCan (h₀ F₁ R : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if h : IsCoprime R F₁ ∧ IsCoprime (R + h₀) F₁ then
    (derivative F₁) ^ 2 *
      (Classical.choose (exists_zmod2_sq_inv F₁ R h.1) +
        Classical.choose (exists_zmod2_sq_inv F₁ (R + h₀) h.2))
  else 0

/-- The symplectic half-rank of the canonical polar form on the box of degree `< m - deg F₁`. -/
noncomputable def polarHalfRank (m : ℕ) (h₀ F₁ R : (ZMod 2)[X]) : ℕ :=
  ((m - F₁.natDegree) -
    Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap
      (Part15b.polarBilin (m - F₁.natDegree) F₁ (polarWeightCan h₀ F₁ R))))) / 2

/-! ## 3. Unconditional alternating rank parity for all `W` -/

/-- The polar form is alternating, unconditionally for every weight `W` (including `W = 0`). -/
theorem polarBilin_alt (k : ℕ) (F₁ W : (ZMod 2)[X]) (x : Polynomial.degreeLT (ZMod 2) k) :
    Part15b.polarBilin k F₁ W x x = 0 := by
  change Part11.resInf (W * (x.1 * x.1 ^ 2 + x.1 ^ 2 * x.1)) F₁ = 0
  have hid : W * (x.1 * x.1 ^ 2 + x.1 ^ 2 * x.1) = 0 := by
    have h : x.1 * x.1 ^ 2 + x.1 ^ 2 * x.1 = (2 : (ZMod 2)[X]) * x.1 ^ 3 := by ring
    rw [h, zmod2_two_eq_zero_poly, zero_mul, mul_zero]
  rw [hid, Part11.resInf_zero]

/-- The symplectic rank `k - dim ker B` of the polar form is even, hence equals twice its half. -/
theorem polarBilin_rank_eq_two_mul_halfRank (k : ℕ) (F₁ W : (ZMod 2)[X]) :
    k - Module.finrank (ZMod 2) (LinearMap.ker
        (Part7.radicalMap (Part15b.polarBilin k F₁ W))) =
      2 * ((k - Module.finrank (ZMod 2) (LinearMap.ker
        (Part7.radicalMap (Part15b.polarBilin k F₁ W)))) / 2) := by
  have hdim : Module.finrank (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) = k := by
    rw [(Polynomial.degreeLTEquiv (ZMod 2) k).finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  have halt : ∀ x : Polynomial.degreeLT (ZMod 2) k,
      Part7.radicalMap (Part15b.polarBilin k F₁ W) x x = 0 :=
    fun x => polarBilin_alt k F₁ W x
  have hev : Even (k - Module.finrank (ZMod 2)
      (LinearMap.ker (Part7.radicalMap (Part15b.polarBilin k F₁ W)))) := by
    have h := Part1.alternating_rank_even_aux k (Polynomial.degreeLT (ZMod 2) k) hdim
      (Part7.radicalMap (Part15b.polarBilin k F₁ W)) halt
    rwa [hdim] at h
  obtain ⟨ρ, hρ⟩ := hev
  omega

/-! ## 4. Discharging the `hcos` field modulo the Euler bridge -/

private lemma mul_one_five' (a b : ZMod 2) :
    (if a = 0 then (1 : ZMod 8) else 5) * (if b = 0 then 1 else 5) =
      if a + b = 0 then 1 else 5 := by
  have h : ∀ a b : ZMod 2,
      (if a = 0 then (1 : ZMod 8) else 5) * (if b = 0 then 1 else 5) =
        if a + b = 0 then 1 else 5 := by decide
  exact h a b

private lemma ite_one_five (c : ZMod 2) :
    (if (if c = 0 then (1 : ZMod 8) else 5) = 1 then (1 : ℤ) else -1) =
      if c = 0 then 1 else -1 := by
  have h : ∀ c : ZMod 2,
      (if (if c = 0 then (1 : ZMod 8) else 5) = 1 then (1 : ℤ) else -1) =
        if c = 0 then 1 else -1 := by decide
  exact h c

/-- **The `hcos` field, discharged modulo the Euler bridge.**  For every bulk fiber `(F₁, R)` the
explicit finite-place quadratic form `q_fin` and the canonical polar form
`polarBilin (m - deg F₁) F₁ (polarWeightCan h₀ F₁ R)` satisfy all four requirements of the `hcos`
hypothesis of `Part7.theorem_1_3_i_zmod2_assembly`, with `ρ := polarHalfRank m h₀`. -/
theorem hcos_discharged_of_euler_bridge
    (m d D : ℕ) (hd : d < m) (hD1 : 1 ≤ D) (h₀ : (ZMod 2)[X])
    (hD_deg : h₀.natDegree < D) (hD_half : m + h₀.natDegree ≤ 2 * D)
    (hbridge : EulerFactorBridgeProp) :
    ∀ (F₁ R : (ZMod 2)[X]), F₁ ≠ 0 → D ≤ F₁.natDegree → F₁.natDegree ≤ d →
      R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree →
      IsCoprime R F₁ → IsCoprime (R + h₀) F₁ →
      ∃ (q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2)
        (B : LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree))),
        (∀ x y, B x y = q (x + y) + q x + q y + q 0) ∧
        (∀ x, B x x = 0) ∧
        (m - F₁.natDegree) -
          Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B)) =
            2 * polarHalfRank m h₀ F₁ R ∧
        (∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
          Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1) *
            Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + h₀ ^ 2) =
            if q Q = 0 then 1 else -1) := by
  intro F₁ R hF₁ne hD_le hF₁_le hR hcop hcoph
  have hF₁m : F₁.Monic := zmod2_monic_of_ne_zero hF₁ne
  have hd₁ : 1 ≤ F₁.natDegree := le_trans hD1 hD_le
  have hm : F₁.natDegree < m := by omega
  have hh₀ : h₀ ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree :=
    mem_degreeLT_of_natDegree_lt (by omega)
  set V := Classical.choose (exists_zmod2_sq_inv F₁ R hcop)
  set Vh := Classical.choose (exists_zmod2_sq_inv F₁ (R + h₀) hcoph)
  have hV : F₁ ^ 2 ∣ R * V - 1 := Classical.choose_spec (exists_zmod2_sq_inv F₁ R hcop)
  have hVh : F₁ ^ 2 ∣ (R + h₀) * Vh - 1 :=
    Classical.choose_spec (exists_zmod2_sq_inv F₁ (R + h₀) hcoph)
  have hW : polarWeightCan h₀ F₁ R = (derivative F₁) ^ 2 * (V + Vh) := by
    unfold polarWeightCan
    rw [dite_eq_left ⟨hcop, hcoph⟩]
  have hmapF₁ : (Part15b.liftZMod2' F₁).map (Int.castRingHom (ZMod 2)) = F₁ := liftZMod2'_map' F₁
  have hF₁mon : (Part15b.liftZMod2' F₁).Monic := liftZMod2'_monic' F₁ hF₁m
  have hF₁deg : (Part15b.liftZMod2' F₁).natDegree = F₁.natDegree := liftZMod2'_natDegree' F₁ hF₁m
  let q_fin : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2 := fun Q =>
    Part15b.finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + Q.1) +
      Part15b.finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + Q.1)
  have hphi : ∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
      ((Part10.polyRes (Part15a.henselA (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁))
          (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁)) : ℤ) : ZMod 8) =
        if Part15b.finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + Q.1) = 0 then 1 else 5 := by
    intro Q
    exact hbridge (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁) F₁ R
      (Polynomial.X ^ (m - F₁.natDegree) + Q.1) V
      (Part15b.cosetF0_monic hF₁m hd₁ hR m hm Q).1 hF₁mon hF₁m hd₁ hmapF₁
      (Part15b.cosetF0_map_zmod2 F₁ R m Q) hcop hV
  have hphih : ∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
      ((Part10.polyRes
          (Part15a.henselA (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' h₀)
            (Part15b.liftZMod2' F₁))
          (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' h₀)
            (Part15b.liftZMod2' F₁)) : ℤ) : ZMod 8) =
        if Part15b.finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + Q.1) = 0 then
          1 else 5 := by
    intro Q
    exact hbridge (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' h₀) (Part15b.liftZMod2' F₁) F₁
      (R + h₀) (Polynomial.X ^ (m - F₁.natDegree) + Q.1) Vh
      (Part15b.cosetF0h_monic hF₁m hd₁ hR hh₀ m hm Q).1 hF₁mon hF₁m hd₁ hmapF₁
      (Part15b.cosetF0h_map_zmod2 F₁ R h₀ m Q) hcoph hVh
  have hprod : ∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
      ((Part10.polyRes (Part15a.henselA (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁))
          (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁)) : ℤ) : ZMod 8) *
        ((Part10.polyRes
            (Part15a.henselA (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' h₀)
              (Part15b.liftZMod2' F₁))
            (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' h₀)
              (Part15b.liftZMod2' F₁)) : ℤ) : ZMod 8) =
        if q_fin Q = 0 then 1 else 5 := by
    intro Q
    rw [hphi Q, hphih Q]
    exact mul_one_five' _ _
  have hpolar : ∀ U W' : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
      q_fin (U + W') + q_fin U + q_fin W' + q_fin 0 =
        Part15b.polarBilin (m - F₁.natDegree) F₁ (polarWeightCan h₀ F₁ R) U W' := by
    intro U W'
    rw [hW]
    have hp : Part15b.polarBilin (m - F₁.natDegree) F₁ ((derivative F₁) ^ 2 * (V + Vh)) U W' =
        Part11.resInf
          ((derivative F₁) ^ 2 * (V + Vh) * (U.1 * W'.1 ^ 2 + U.1 ^ 2 * W'.1)) F₁ := rfl
    rw [hp]
    have h1 := Part15b.finite_place_trace_cubic_polar hF₁m hd₁ hV (m - F₁.natDegree) U.1 W'.1
    have h2 := Part15b.finite_place_trace_cubic_polar hF₁m hd₁ hVh (m - F₁.natDegree) U.1 W'.1
    have e : q_fin (U + W') + q_fin U + q_fin W' + q_fin 0 =
        (Part15b.finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1) +
          Part15b.finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + U.1) +
          Part15b.finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + W'.1) +
          Part15b.finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree))) +
        (Part15b.finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1) +
          Part15b.finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + U.1) +
          Part15b.finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + W'.1) +
          Part15b.finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree))) := by
      dsimp only [q_fin]
      simp only [Submodule.coe_add, Submodule.coe_zero]
      have harg1 : Polynomial.X ^ (m - F₁.natDegree) + (U.1 + W'.1) =
          Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1 := by ring
      have harg2 : Polynomial.X ^ (m - F₁.natDegree) + (0 : (ZMod 2)[X]) =
          Polynomial.X ^ (m - F₁.natDegree) := by ring
      rw [harg1, harg2]
      ring
    rw [e, h1, h2, ← Part11.resInf_add]
    congr 1
    ring
  refine ⟨q_fin, Part15b.polarBilin (m - F₁.natDegree) F₁ (polarWeightCan h₀ F₁ R),
    ?_, ?_, ?_, ?_⟩
  · intro x y
    exact (hpolar x y).symm
  · intro x
    exact polarBilin_alt (m - F₁.natDegree) F₁ (polarWeightCan h₀ F₁ R) x
  · exact polarBilin_rank_eq_two_mul_halfRank (m - F₁.natDegree) F₁ (polarWeightCan h₀ F₁ R)
  · intro Q
    obtain ⟨hF₀m, hF₀deg⟩ := Part15b.cosetF0_monic hF₁m hd₁ hR m hm Q
    have hmap₁ : (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁)).map
        (Int.castRingHom (ZMod 2)) = Part7.cosetPolyMonic m F₁ R Q.1 := by
      unfold Part15a.frobLift Part7.cosetPolyMonic
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X]
      rw [Part15b.cosetF0_map_zmod2, liftZMod2'_map']
    have hmap₂ : (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' h₀)
        (Part15b.liftZMod2' F₁)).map (Int.castRingHom (ZMod 2)) =
        Part7.cosetPolyMonic m F₁ R Q.1 + h₀ ^ 2 := by
      unfold Part15a.frobLift Part7.cosetPolyMonic
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X]
      rw [Part15b.cosetF0_map_zmod2, liftZMod2'_map', liftZMod2'_map']
      rw [char2_add_sq_poly']
      ring
    have hdegbound : (Part15b.cosetF0 F₁ R m Q).natDegree + (Part15b.liftZMod2' h₀).natDegree ≤
        2 * (Part15b.liftZMod2' F₁).natDegree := by
      rw [hF₀deg, hF₁deg]
      have h1 : (Part15b.liftZMod2' h₀).natDegree ≤ h₀.natDegree := liftZMod2'_natDegree_le' h₀
      omega
    have hsd := Part15a.coset_signedDisc_prod_eq_finite_place_mod8
      (F₀ := Part15b.cosetF0 F₁ R m Q) (F₁ := Part15b.liftZMod2' F₁)
      (h := Part15b.liftZMod2' h₀) (m := m) (F₁q := F₁) (R := R) (Q := Q.1) (h₀ := h₀)
      hF₀m hF₁mon (by rw [hF₁deg]; exact hd₁) (by rw [hF₁deg, hF₀deg]; exact hm) hdegbound
      hmap₁ hmap₂ hcop hcoph
    rw [hsd, hprod Q, ite_one_five]

/-! ## 5. The `hcos`-free headline assembly -/

open Classical in
/-- **Headline.**  The normalized two-point correlation over `F_{m,d}(𝔽₂)` is bounded by the
assembled per-coset Dickson bounds with `ρ := polarHalfRank m h₀` plus the trivial tail, with the
`hcos` hypothesis of `Part7.theorem_1_3_i_zmod2_assembly` eliminated modulo
`EulerFactorBridgeProp`. -/
theorem theorem_1_3_i_zmod2_no_hcos_of_euler_bridge
    (m d D : ℕ) (hd : d < m) (hD1 : 1 ≤ D) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    (hD_deg : h₀.natDegree < D) (hD_half : m + h₀.natDegree ≤ 2 * D)
    (hbridge : EulerFactorBridgeProp) :
    |(1 / (2 : ℝ) ^ (m + d + 1)) *
        (∑ F : Part7.FamilyFmd m d, (Part7.muZMod2 F.1 * Part7.muZMod2 (F.1 + h₀ ^ 2) : ℝ))|
      ≤ (1 / (2 : ℝ) ^ (m + d + 1)) *
        ((∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R ∈ Finset.univ.filter
                (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                  IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
              (2 : ℝ) ^ (m - F₁.1.natDegree - polarHalfRank m h₀ F₁.1 R.1)) +
          (∑ _F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 = 0 ∨ F₁.1.natDegree < D),
            (2 : ℝ) ^ m)) :=
  Part7.theorem_1_3_i_zmod2_assembly m d D hd h₀ hh₀ (polarHalfRank m h₀)
    (hcos_discharged_of_euler_bridge m d D hd hD1 h₀ hD_deg hD_half hbridge)

/-! ## 6. Dickson radical-size rewrite and the normalized sqrt-kernel bound -/

open Classical in
/-- **The Dickson radical-size rewrite.**  `2^{m - deg F₁ - ρ}` is the radical size
`√(|V_{m - deg F₁}| · |ker B_{F₁, R}|)`. -/
theorem two_pow_sub_halfRank_eq_sqrt (m : ℕ) (h₀ F₁ R : (ZMod 2)[X]) :
    (2 : ℝ) ^ (m - F₁.natDegree - polarHalfRank m h₀ F₁ R) =
      Real.sqrt ((2 : ℝ) ^ (m - F₁.natDegree) *
        (Fintype.card (LinearMap.ker (Part7.radicalMap
          (Part15b.polarBilin (m - F₁.natDegree) F₁ (polarWeightCan h₀ F₁ R)))) : ℝ)) := by
  set k := m - F₁.natDegree
  set S := LinearMap.ker (Part7.radicalMap
    (Part15b.polarBilin k F₁ (polarWeightCan h₀ F₁ R)))
  have hcard : Fintype.card S = 2 ^ Module.finrank (ZMod 2) S := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
    simpa [ZMod.card] using h
  have hrank : k - Module.finrank (ZMod 2) S = 2 * polarHalfRank m h₀ F₁ R :=
    polarBilin_rank_eq_two_mul_halfRank k F₁ (polarWeightCan h₀ F₁ R)
  have hdim : Module.finrank (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) = k := by
    rw [(Polynomial.degreeLTEquiv (ZMod 2) k).finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  have hle : Module.finrank (ZMod 2) S ≤ k := by
    have h := Submodule.finrank_le S
    rwa [hdim] at h
  have hkr : k + Module.finrank (ZMod 2) S = 2 * (k - polarHalfRank m h₀ F₁ R) := by omega
  rw [hcard]
  push_cast
  rw [← pow_add, hkr, mul_comm 2 (k - polarHalfRank m h₀ F₁ R), pow_mul]
  exact (Real.sqrt_sq (by positivity)).symm

open Classical in
/-- **The `hcos`-free headline in the explicit paper Theorem 1.3(i) radical-size form.** -/
theorem theorem_1_3_i_zmod2_sqrt_kernel_bound_of_euler_bridge
    (m d D : ℕ) (hd : d < m) (hD1 : 1 ≤ D) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    (hD_deg : h₀.natDegree < D) (hD_half : m + h₀.natDegree ≤ 2 * D)
    (hbridge : EulerFactorBridgeProp) :
    |(1 / (2 : ℝ) ^ (m + d + 1)) *
        (∑ F : Part7.FamilyFmd m d, (Part7.muZMod2 F.1 * Part7.muZMod2 (F.1 + h₀ ^ 2) : ℝ))|
      ≤ (1 / (2 : ℝ) ^ (m + d + 1)) *
        ((∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R ∈ Finset.univ.filter
                (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                  IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
              Real.sqrt ((2 : ℝ) ^ (m - F₁.1.natDegree) *
                (Fintype.card (LinearMap.ker (Part7.radicalMap
                  (Part15b.polarBilin (m - F₁.1.natDegree) F₁.1
                    (polarWeightCan h₀ F₁.1 R.1)))) : ℝ))) +
          (∑ _F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 = 0 ∨ F₁.1.natDegree < D),
            (2 : ℝ) ^ m)) := by
  have heq : (∑ F₁ ∈ Finset.univ.filter
        (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
      ∑ R ∈ Finset.univ.filter
          (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
            IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
        (2 : ℝ) ^ (m - F₁.1.natDegree - polarHalfRank m h₀ F₁.1 R.1)) =
      (∑ F₁ ∈ Finset.univ.filter
        (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) => F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
      ∑ R ∈ Finset.univ.filter
          (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
            IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
        Real.sqrt ((2 : ℝ) ^ (m - F₁.1.natDegree) *
          (Fintype.card (LinearMap.ker (Part7.radicalMap
            (Part15b.polarBilin (m - F₁.1.natDegree) F₁.1
              (polarWeightCan h₀ F₁.1 R.1)))) : ℝ))) := by
    simp_rw [two_pow_sub_halfRank_eq_sqrt]
  refine (theorem_1_3_i_zmod2_no_hcos_of_euler_bridge m d D hd hD1 h₀ hh₀ hD_deg hD_half
    hbridge).trans ?_
  rw [heq]

/-! ## 7. Unconditional Theorem 1.3(i) over `(ZMod 2)[X]` (zero `hcos`, zero bridge hypothesis) -/

/-- **Unconditional per-factor Euler bridge**, discharged by `Part15c.finite_place_euler_factor_bridge`. -/
theorem euler_factor_bridge_unconditional : EulerFactorBridgeProp :=
  Part15c.finite_place_euler_factor_bridge

open Classical in
/-- **Theorem 1.3(i) over `(ZMod 2)[X]`, unconditional (`hcos`-free).**  The normalized two-point
correlation over `F_{m,d}(𝔽₂)` is bounded by the assembled per-coset Dickson bounds with
`ρ := polarHalfRank m h₀` plus the trivial tail, with zero `hcos` or bridge hypotheses. -/
theorem theorem_1_3_i_zmod2_unconditional
    (m d D : ℕ) (hd : d < m) (hD1 : 1 ≤ D) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    (hD_deg : h₀.natDegree < D) (hD_half : m + h₀.natDegree ≤ 2 * D) :
    |(1 / (2 : ℝ) ^ (m + d + 1)) *
        (∑ F : Part7.FamilyFmd m d, (Part7.muZMod2 F.1 * Part7.muZMod2 (F.1 + h₀ ^ 2) : ℝ))|
      ≤ (1 / (2 : ℝ) ^ (m + d + 1)) *
        ((∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R ∈ Finset.univ.filter
                (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                  IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
              (2 : ℝ) ^ (m - F₁.1.natDegree - polarHalfRank m h₀ F₁.1 R.1)) +
          (∑ _F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 = 0 ∨ F₁.1.natDegree < D),
            (2 : ℝ) ^ m)) :=
  theorem_1_3_i_zmod2_no_hcos_of_euler_bridge m d D hd hD1 h₀ hh₀ hD_deg hD_half
    euler_factor_bridge_unconditional

open Classical in
/-- **Theorem 1.3(i) over `(ZMod 2)[X]`, unconditional radical-size (`√(|V|·|ker B|)`) form.** -/
theorem theorem_1_3_i_zmod2_sqrt_kernel_bound_unconditional
    (m d D : ℕ) (hd : d < m) (hD1 : 1 ≤ D) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    (hD_deg : h₀.natDegree < D) (hD_half : m + h₀.natDegree ≤ 2 * D) :
    |(1 / (2 : ℝ) ^ (m + d + 1)) *
        (∑ F : Part7.FamilyFmd m d, (Part7.muZMod2 F.1 * Part7.muZMod2 (F.1 + h₀ ^ 2) : ℝ))|
      ≤ (1 / (2 : ℝ) ^ (m + d + 1)) *
        ((∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R ∈ Finset.univ.filter
                (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                  IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
              Real.sqrt ((2 : ℝ) ^ (m - F₁.1.natDegree) *
                (Fintype.card (LinearMap.ker (Part7.radicalMap
                  (Part15b.polarBilin (m - F₁.1.natDegree) F₁.1
                    (polarWeightCan h₀ F₁.1 R.1)))) : ℝ))) +
          (∑ _F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 = 0 ∨ F₁.1.natDegree < D),
            (2 : ℝ) ^ m)) :=
  theorem_1_3_i_zmod2_sqrt_kernel_bound_of_euler_bridge m d D hd hD1 h₀ hh₀ hD_deg hD_half
    euler_factor_bridge_unconditional

end Char2Chowla.Part15d
