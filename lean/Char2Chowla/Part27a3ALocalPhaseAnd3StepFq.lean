/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27a2BStickelbergerGlobalFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27a3A: Local Double-Frobenius Pure-Cube Phase & 3-Step Cubic Annihilation over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`):
1. Residue field `AdjoinRoot P` for monic irreducible `P ∈ K[X]`, `sigmaRootK P` (`σ⁴ = X̄`),
   local trace `trEF2 P = trK ∘ trEK P` proved equal to `trK (K := AdjoinRoot P)`, giving
   `trEF2_sq` and `trEF2_ne_zero`.
2. CRT splitting of `phiDFK M F₀ W` into `∑ P ∈ irredSuppK M, phiPK M F₀ W P`, congruence
   invariance of `phiPK`, and the **Local Pure-Cube Law** at simple primes `P ∥ M`:
   `trK (phiPK M F₀ W P) = localPhiSimpleK P M (split0K F₀) (split1K F₀) hP`.
3. Frobenius-norm subspaces `subBoxK`, `frobNormSubspaceK` (`|Y_FN(B)| = q^{α + β - deg B}`),
   multiplicative finite-difference operator `deltaListK`, characteristic-2 cubic 3-difference
   annihilation (`3! = 6 ≡ 0 mod 2`), local 3-step cubic annihilation (`lem_3step_cubic_annihilation_local_Fq`),
   and global `L¹` pole-avoidance bound (`lem_3step_cubic_annihilation_l1_Fq`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27a3A

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open scoped Classical

/-! ## §1. Local Residue Field `AdjoinRoot P` and Trace `trEF2 P` -/

section LocalField

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
/-- `CharP (AdjoinRoot P) 2` for irreducible `P ∈ K[X]`. -/
theorem charPAdjoinRootK (P : K[X]) [Fact (Irreducible P)] :
    CharP (AdjoinRoot P) 2 :=
  charP_of_injective_algebraMap (algebraMap K (AdjoinRoot P)).injective 2

/-- `Fintype (AdjoinRoot P)` for irreducible `P ∈ K[X]`. -/
@[instance_reducible] noncomputable def fintypeAdjoinRootK (P : K[X]) [Fact (Irreducible P)] :
    Fintype (AdjoinRoot P) :=
  haveI : Module.Finite K (AdjoinRoot P) := (AdjoinRoot.powerBasis (Fact.out : Irreducible P).ne_zero).finite
  haveI : Finite (AdjoinRoot P) := Module.finite_of_finite K
  Fintype.ofFinite (AdjoinRoot P)

omit [CharP K 2] in
theorem card_adjoinRootK (P : K[X]) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P) = qK K ^ P.natDegree := by
  have hIrr : Irreducible P := Fact.out
  have hfin : Module.finrank K (AdjoinRoot P) = P.natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hIrr.ne_zero),
      AdjoinRoot.powerBasis_dim hIrr.ne_zero]
  have h := Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot P)
  simpa [qK, hfin] using h

/-- Unique fourth root `σ ∈ AdjoinRoot P` of `X̄ = AdjoinRoot.root P` (`σ⁴ = X̄`). -/
noncomputable def sigmaRootK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  sqrtK (sqrtK (AdjoinRoot.root P))

omit [Fintype K] [CharP K 2] in
theorem sigmaRootK_pow_four (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (sigmaRootK P) ^ 4 = AdjoinRoot.root P := by
  unfold sigmaRootK
  calc (sqrtK (sqrtK (AdjoinRoot.root P))) ^ 4
      = ((sqrtK (sqrtK (AdjoinRoot.root P))) ^ 2) ^ 2 := by ring
    _ = (sqrtK (AdjoinRoot.root P)) ^ 2 := by rw [sq_sqrtK]
    _ = AdjoinRoot.root P := sq_sqrtK _

/-- Local derivative root `dLocalK P M = mk P (split1K M)` in `AdjoinRoot P`. -/
noncomputable def dLocalK (P M : K[X]) [Fact (Irreducible P)] : AdjoinRoot P :=
  AdjoinRoot.mk P (split1K M)

/-- Local pole coordinate `etaLocalK P u = mk P (split0K u) + σ² · mk P (split1K u)`. -/
noncomputable def etaLocalK (P u : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  AdjoinRoot.mk P (split0K u) + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K u)

theorem etaLocalK_sq (P u : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (etaLocalK P u) ^ 2 = AdjoinRoot.mk P u := by
  unfold etaLocalK
  rw [CharTwo.add_sq, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, sigmaRootK_pow_four]
  conv_rhs => rw [frobenius_split_exists_K u]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X]

theorem dLocalK_ne_zero {P M : K[X]} [Fact (Irreducible P)] (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M) :
    dLocalK P M ≠ 0 := by
  intro h0
  have hsq : (dLocalK P M) ^ 2 = 0 := by rw [h0]; ring
  have hd : AdjoinRoot.mk P M.derivative = 0 := by
    rw [derivative_eq_split1K_sq, map_pow]; exact hsq
  have hPdM' : P ∣ M.derivative := AdjoinRoot.mk_eq_zero.mp hd
  obtain ⟨Q, rfl⟩ := hP1
  rw [Polynomial.derivative_mul] at hPdM'
  have hPd1 : P ∣ P.derivative * Q := by
    have hsub : P.derivative * Q = (P.derivative * Q + P * Q.derivative) - P * Q.derivative := by ring
    rw [hsub]; exact dvd_sub hPdM' (dvd_mul_right P _)
  have hIrr : Irreducible P := Fact.out
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  rcases hPr.dvd_or_dvd hPd1 with hPdP' | hPdQ
  · have hP'0 : P.derivative ≠ 0 := by
      intro hz
      have hB0 : split1K P = 0 := sq_eq_zero_iff.mp (by rw [← derivative_eq_split1K_sq, hz])
      have hPsq : P = split0K P * split0K P := by
        have h := frobenius_split_exists_K P
        rw [hB0, zero_pow (by decide), mul_zero, add_zero, sq] at h; exact h
      rcases hIrr.isUnit_or_isUnit hPsq with hu | hu
      · exact hIrr.not_isUnit (hPsq ▸ hu.mul hu)
      · exact hIrr.not_isUnit (hPsq ▸ hu.mul hu)
    have hlt : P.derivative.natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt (Irreducible.natDegree_pos hIrr).ne'
    have hle := Polynomial.natDegree_le_of_dvd hPdP' hP'0
    omega
  · obtain ⟨R, rfl⟩ := hPdQ
    exact hP2 ⟨R, by ring⟩

/-- Relative field trace `trEK P : AdjoinRoot P →+ K` via Euler's residue formula
`trEK P (mk P A) = resInfK (A * P') P`. -/
noncomputable def trEK (P : K[X]) [Fact (Irreducible P)] : AdjoinRoot P →+ K where
  toFun z := resInfK ((Classical.choose (AdjoinRoot.mk_surjective z)) * P.derivative) P
  map_zero' := by
    have h := Classical.choose_spec (AdjoinRoot.mk_surjective (0 : AdjoinRoot P))
    have hdvd : P ∣ Classical.choose (AdjoinRoot.mk_surjective (0 : AdjoinRoot P)) :=
      AdjoinRoot.mk_eq_zero.mp h
    exact resInfK_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd P.derivative)
  map_add' x y := by
    set A := Classical.choose (AdjoinRoot.mk_surjective x)
    set B := Classical.choose (AdjoinRoot.mk_surjective y)
    set C := Classical.choose (AdjoinRoot.mk_surjective (x + y))
    have hA : AdjoinRoot.mk P A = x := Classical.choose_spec (AdjoinRoot.mk_surjective x)
    have hB : AdjoinRoot.mk P B = y := Classical.choose_spec (AdjoinRoot.mk_surjective y)
    have hC : AdjoinRoot.mk P C = x + y := Classical.choose_spec (AdjoinRoot.mk_surjective (x + y))
    have hdvd : P ∣ C - (A + B) := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_add, hA, hB, hC, sub_self]
    rw [← resInfK_add_left, ← add_mul]
    exact resInfK_eq_of_dvd_sub (by rw [← sub_mul]; exact dvd_mul_of_dvd_left hdvd P.derivative)

omit [Fintype K] [CharP K 2] in
theorem trEK_mk (P : K[X]) [Fact (Irreducible P)] (A : K[X]) :
    trEK P (AdjoinRoot.mk P A) = resInfK (A * P.derivative) P := by
  change resInfK ((Classical.choose (AdjoinRoot.mk_surjective (AdjoinRoot.mk P A))) * P.derivative) P =
    resInfK (A * P.derivative) P
  set B := Classical.choose (AdjoinRoot.mk_surjective (AdjoinRoot.mk P A))
  have hB : AdjoinRoot.mk P B = AdjoinRoot.mk P A :=
    Classical.choose_spec (AdjoinRoot.mk_surjective (AdjoinRoot.mk P A))
  have hdvd : P ∣ B - A := by rw [← AdjoinRoot.mk_eq_zero, map_sub, hB, sub_self]
  exact resInfK_eq_of_dvd_sub (by rw [← sub_mul]; exact dvd_mul_of_dvd_left hdvd P.derivative)

/-- Absolute `𝔽₂`-trace `trEF2 P = Tr_{K/𝔽₂} ∘ trEK P : AdjoinRoot P →+ ZMod 2`. -/
noncomputable def trEF2 (P : K[X]) [Fact (Irreducible P)] : AdjoinRoot P →+ ZMod 2 :=
  (trK (K := K)).comp (trEK P)

omit [Fintype K] in
theorem trEF2_mk (P : K[X]) [Fact (Irreducible P)] (A : K[X]) :
    trEF2 P (AdjoinRoot.mk P A) = trK (resInfK (A * P.derivative) P) := by
  unfold trEF2; simp [trEK_mk]

/-- Relative trace `trEK P` equals the Frobenius conjugate sum in `P.SplittingField`. -/
private theorem trEK_splitting_sum (P : K[X]) (hPm : P.Monic) [Fact (Irreducible P)]
    (A : K[X]) :
    let L := Polynomial.SplittingField P
    let ι := algebraMap K L
    ∃ (φ : AdjoinRoot P →+* L),
      (∀ c : K, φ (algebraMap K (AdjoinRoot P) c) = ι c) ∧
      ι (trEK P (AdjoinRoot.mk P A)) =
        ∑ k : Fin P.natDegree, (φ (AdjoinRoot.mk P A)) ^ (qK K ^ k.1) := by
  have hIrr : Irreducible P := Fact.out
  set L := Polynomial.SplittingField P
  let _ : Fintype L := Fintype.ofFinite L
  let _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  set ι := algebraMap K L
  have hSplit : Polynomial.Splits (P.map ι) := Polynomial.SplittingField.splits P
  have hPmL : (P.map ι).Monic := hPm.map ι
  have hPdL : (P.map ι).natDegree = P.natDegree := hPm.natDegree_map ι
  have hd_pos : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset'.mp hSplit
  rw [hPmL.leadingCoeff, map_one, one_mul] at hm
  have hm_ne : m ≠ 0 := by
    intro h0; rw [h0, Multiset.map_zero, Multiset.prod_zero] at hm
    have hdeg := congrArg Polynomial.natDegree hm; rw [hPdL, Polynomial.natDegree_one] at hdeg; omega
  obtain ⟨α₀, hα₀m⟩ := Multiset.exists_mem_of_ne_zero hm_ne
  have hα₀_root : (P.map ι).eval α₀ = 0 := by
    rw [hm, Polynomial.eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
      ⟨Polynomial.X + Polynomial.C α₀, Multiset.mem_map.mpr ⟨α₀, hα₀m, rfl⟩, by simp [add_self_K]⟩)
  let φ : AdjoinRoot P →+* L :=
    AdjoinRoot.lift ι α₀ (by simpa [Polynomial.eval₂_eq_eval_map] using hα₀_root)
  have hφ_mk : ∀ B : K[X], φ (AdjoinRoot.mk P B) = (B.map ι).eval α₀ := fun B => by
    simp [φ, AdjoinRoot.lift_mk, Polynomial.eval₂_eq_eval_map]
  have hev_q : ∀ (Q : K[X]) (x : L), (Q.map ι).eval (x ^ qK K) = ((Q.map ι).eval x) ^ qK K := by
    intro Q x
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, Polynomial.eval_add, hp, hq]
      rw [qK_eq_two_pow_rankK, add_pow_char_pow]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
      rw [← map_pow, pow_qK_eq_self, ← pow_mul, mul_comm (qK K) n, pow_mul]
  set d := P.natDegree
  let α : Fin d → L := fun k => α₀ ^ (qK K ^ k.1)
  have hα_root : ∀ k : Fin d, (P.map ι).eval (α k) = 0 := fun k => by
    dsimp only [α]
    induction k.1 with
    | zero => simpa using hα₀_root
    | succ t ih => rw [pow_succ, pow_mul, hev_q, ih, zero_pow (Nat.ne_of_gt qK_pos)]
  have hα_inj : Function.Injective α := by
    have hq_inj : Function.Injective (fun x : L => x ^ qK K) := by
      intro x y hxy; rw [qK_eq_two_pow_rankK] at hxy
      have hit : ∀ k : ℕ, ∀ a b : L, a ^ (2 ^ k) = b ^ (2 ^ k) → a = b := fun k => by
        induction k with
        | zero => intro a b h; simpa using h
        | succ k ih =>
          intro a b h; rw [pow_succ, pow_mul, pow_mul] at h
          exact ih a b ((frobenius_inj L 2) (by simpa [frobenius_def] using h))
      exact hit (rankK K) x y hxy
    have hit_q : ∀ t : ℕ, Function.Injective (fun x : L => x ^ (qK K ^ t)) := fun t => by
      induction t with
      | zero => intro a b h; simpa using h
      | succ t ih =>
        intro a b h; dsimp only at h
        rw [pow_succ, pow_mul, pow_mul] at h; exact ih (hq_inj h)
    have hlt_absurd : ∀ i j : Fin d, i.1 < j.1 → α i = α j → False := fun i j hlt hij => by
      have hpow_eq : (α₀ ^ (qK K ^ (j.1 - i.1))) ^ (qK K ^ i.1) = α₀ ^ (qK K ^ i.1) := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]; exact hij.symm
      have hfix : α₀ ^ (qK K ^ (j.1 - i.1)) = α₀ := hit_q i.1 hpow_eq
      have hfixE : (AdjoinRoot.root P) ^ (qK K ^ (j.1 - i.1)) = AdjoinRoot.root P :=
        φ.injective (by rw [map_pow, AdjoinRoot.lift_root, hfix])
      have hdvd : P ∣ Polynomial.X ^ (qK K ^ (j.1 - i.1)) - Polynomial.X := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]; exact hfixE
      have hdiv := (irreducible_dvd_X_pow_q_pow_sub_X_iff hIrr (by omega)).mp hdvd
      have hle := Nat.le_of_dvd (by omega) hdiv
      omega
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd hij (hlt_absurd i j hlt)
    · exact Fin.ext heq
    · exact absurd hij.symm (hlt_absurd j i hgt)
  set S : Finset L := Finset.univ.image α
  have hP_prod : P.map ι = ∏ r ∈ S, (Polynomial.X + Polynomial.C r) := by
    have hQm : (∏ r ∈ S, (Polynomial.X + Polynomial.C r)).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)
    have hQd : (∏ r ∈ S, (Polynomial.X + Polynomial.C r)).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)]
      simp [S, Finset.card_image_of_injective _ hα_inj]
    have hQdvd : (∏ r ∈ S, (Polynomial.X + Polynomial.C r)) ∣ P.map ι := by
      have hgen : ∀ T : Finset L, (∀ r ∈ T, (P.map ι).eval r = 0) →
          (∏ r ∈ T, (Polynomial.X + Polynomial.C r)) ∣ P.map ι := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hT; rw [Finset.prod_insert ha]
          have hcop : IsCoprime (Polynomial.X + Polynomial.C a)
              (∏ r ∈ s, (Polynomial.X + Polynomial.C r)) := by
            refine IsCoprime.prod_right (fun r hr => ?_)
            have hne : a + r ≠ 0 := fun h0 => ha (((add_eq_zero_iff_eq_K (K := L)).mp h0) ▸ hr)
            refine ⟨Polynomial.C (a + r)⁻¹, Polynomial.C (a + r)⁻¹, ?_⟩
            have hsum : (Polynomial.X + Polynomial.C a) + (Polynomial.X + Polynomial.C r) =
                Polynomial.C (a + r) := by
              rw [map_add]
              calc Polynomial.X + Polynomial.C a + (Polynomial.X + Polynomial.C r)
                  = (Polynomial.X + Polynomial.X) + (Polynomial.C a + Polynomial.C r) := by ring
                _ = Polynomial.C a + Polynomial.C r := by rw [add_self_polyK, zero_add]
            rw [← mul_add, hsum, ← map_mul, inv_mul_cancel₀ hne, map_one]
          have hd1 : Polynomial.X + Polynomial.C a ∣ P.map ι := by
            rw [show Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C a by
              rw [sub_eq_add_polyK], Polynomial.dvd_iff_isRoot]
            exact hT a (Finset.mem_insert_self a s)
          exact hcop.mul_dvd hd1 (ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)))
      exact hgen S (fun r hr => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr; exact hα_root k)
    obtain ⟨c, hc⟩ := hQdvd
    have hc0 : c ≠ 0 := fun h => hPmL.ne_zero (by rw [hc, h, mul_zero])
    have hcd : c.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hc
      rw [hPdL, Polynomial.natDegree_mul hQm.ne_zero hc0, hQd] at h; omega
    have hcm : c.Monic := by
      have h := congrArg Polynomial.leadingCoeff hc
      rw [hPmL.leadingCoeff, Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul] at h
      exact h.symm
    rw [hc, Polynomial.eq_one_of_monic_natDegree_zero hcm hcd, mul_one]
  refine ⟨φ, fun c => by simp [φ, AdjoinRoot.lift_of, ι]; rfl, ?_⟩
  rw [trEK_mk, resInfK_map ι, Polynomial.map_mul, ← Polynomial.derivative_map, hP_prod,
    resInfK_prod_linear_char2, Finset.sum_image (fun i _ j _ h => hα_inj h)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hder_eq : (P.map ι).derivative.eval (α k) = ∏ r' ∈ S.erase (α k), (α k + r') := by
    have hfac : P.map ι = (∏ r' ∈ S.erase (α k), (Polynomial.X + Polynomial.C r')) *
        (Polynomial.X + Polynomial.C (α k)) := by
      rw [hP_prod]
      exact (Finset.prod_erase_mul S (fun r => Polynomial.X + Polynomial.C r)
        (Finset.mem_image_of_mem α (Finset.mem_univ k))).symm
    rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_self_K, mul_zero, zero_add,
      Polynomial.eval_one, mul_one, Polynomial.eval_prod]
    exact Finset.prod_congr rfl (fun _ _ => by simp)
  have hprod_ne : (∏ r' ∈ S.erase (α k), (α k + r')) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r' hr' h0 =>
      (Finset.mem_erase.mp hr').1 ((add_eq_zero_iff_eq_K (K := L)).mp h0).symm)
  rw [Polynomial.eval_mul, ← hP_prod, hder_eq,
    mul_div_cancel_right₀ _ hprod_ne, hφ_mk]
  have hiter_ev : ∀ t : ℕ, (A.map ι).eval (α₀ ^ (qK K ^ t)) = ((A.map ι).eval α₀) ^ (qK K ^ t) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, pow_mul, ← ih, hev_q]
  exact hiter_ev k.1

/-- Key identification: `trEF2 P = trK (K := AdjoinRoot P)` (via `P.SplittingField`!). -/
theorem trEF2_eq_trK (P : K[X]) (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (z : AdjoinRoot P) :
    trEF2 P z = trK (K := AdjoinRoot P) z := by
  obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective z
  set L := Polynomial.SplittingField P
  let _ : Fintype L := Fintype.ofFinite L
  let _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  set ι := algebraMap K L
  set d := P.natDegree
  obtain ⟨φ, _, htr_map⟩ := trEK_splitting_sum P hPm A
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let _ : Algebra (ZMod 2) (AdjoinRoot P) := ZMod.algebra (AdjoinRoot P) 2
  let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
  apply FaithfulSMul.algebraMap_injective (ZMod 2) L
  have hcompK : algebraMap (ZMod 2) L (trEF2 P (AdjoinRoot.mk P A)) =
      ι (algebraMap (ZMod 2) K (trK (trEK P (AdjoinRoot.mk P A)))) :=
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod 2) L) (ι.comp (algebraMap (ZMod 2) K))) _
  have hcompE : algebraMap (ZMod 2) L (trK (K := AdjoinRoot P) (AdjoinRoot.mk P A)) =
      φ (algebraMap (ZMod 2) (AdjoinRoot P) (trK (K := AdjoinRoot P) (AdjoinRoot.mk P A))) :=
    RingHom.congr_fun (Subsingleton.elim (algebraMap (ZMod 2) L) (φ.comp (algebraMap (ZMod 2) (AdjoinRoot P)))) _
  rw [hcompK, hcompE, algebraMap_trK_eq_sum_pow (K := K),
    algebraMap_trK_eq_sum_pow (K := AdjoinRoot P), map_sum, map_sum]
  have hrankE : rankK (AdjoinRoot P) = rankK K * d := by
    have hcard1 : qK (AdjoinRoot P) = 2 ^ rankK (AdjoinRoot P) := qK_eq_two_pow_rankK
    have hcard2 : qK (AdjoinRoot P) = 2 ^ (rankK K * d) := by
      rw [qK, card_adjoinRootK P, qK_eq_two_pow_rankK, ← pow_mul]
    exact Nat.pow_right_injective (by decide : 1 < 2) (hcard1.symm.trans hcard2)
  rw [hrankE]
  have hlhs : (∑ i ∈ Finset.range (rankK K), ι (trEK P (AdjoinRoot.mk P A) ^ 2 ^ i)) =
      ∑ i ∈ Finset.range (rankK K), ∑ k : Fin d,
        (φ (AdjoinRoot.mk P A)) ^ (2 ^ (rankK K * k.1 + i)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_pow, htr_map]
    have hsp : (∑ k : Fin d, (φ (AdjoinRoot.mk P A)) ^ (qK K ^ k.1)) ^ (2 ^ i) =
        ∑ k : Fin d, ((φ (AdjoinRoot.mk P A)) ^ (qK K ^ k.1)) ^ (2 ^ i) := by
      have hgen : ∀ (s : Finset (Fin d)) (f : Fin d → L),
          (∑ x ∈ s, f x) ^ (2 ^ i) = ∑ x ∈ s, (f x) ^ (2 ^ i) := fun s f => by
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_ne_zero i (by decide))]
        | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]
      exact hgen _ _
    rw [hsp]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← pow_mul, qK_eq_two_pow_rankK, ← pow_mul, ← pow_add]
  rw [hlhs, Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => rankK K * p.1.1 + p.2) ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hp
    have hi : i < rankK K := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    refine Finset.mem_range.mpr ?_
    calc rankK K * k.1 + i < rankK K * k.1 + rankK K := by omega
      _ = rankK K * (k.1 + 1) := by ring
      _ ≤ rankK K * d := Nat.mul_le_mul_left _ k.2
  · rintro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ heq
    have hi1 : i₁ < rankK K := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have hi2 : i₂ < rankK K := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
    have hq : k₁.1 = k₂.1 := by
      have h1 := congrArg (· / rankK K) heq
      rw [Nat.mul_add_div (one_le_rankK (K := K)), Nat.div_eq_of_lt hi1, add_zero,
        Nat.mul_add_div (one_le_rankK (K := K)), Nat.div_eq_of_lt hi2, add_zero] at h1
      exact h1
    exact Prod.ext (Fin.ext hq) (by dsimp only at heq; rw [hq] at heq; omega)
  · intro j hj
    have hjlt : j < rankK K * d := Finset.mem_range.mp hj
    have hrpos : 0 < rankK K := one_le_rankK (K := K)
    have hqlt : j / rankK K < d := (Nat.div_lt_iff_lt_mul hrpos).mpr (by rw [mul_comm]; exact hjlt)
    refine ⟨(⟨j / rankK K, hqlt⟩, j % rankK K),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.mod_lt j hrpos)⟩,
      Nat.div_add_mod j (rankK K)⟩
  · rintro ⟨k, i⟩ _; simp [map_pow]

theorem trEF2_sq (P : K[X]) (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (z : AdjoinRoot P) :
    trEF2 P (z ^ 2) = trEF2 P z := by
  rw [trEF2_eq_trK P hPm, trEF2_eq_trK P hPm, trK_sq]

theorem trEF2_ne_zero (P : K[X]) (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    ∃ z : AdjoinRoot P, trEF2 P z ≠ 0 := by
  obtain ⟨z, hz⟩ := trK_ne_zero (K := AdjoinRoot P)
  exact ⟨z, by rwa [trEF2_eq_trK P hPm]⟩

end LocalField

/-! ## §2. CRT Splitting of `phiDFK` & Local Pure-Cube Law -/

section LocalPureCube

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Pure-cube local phase at a simple prime `P ∥ M` over `K[X]`. -/
noncomputable def localPhiSimpleK (P M A B : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : ZMod 2 :=
  trEF2 P ((AdjoinRoot.mk P B + sigmaRootK P * dLocalK P M) ^ 3 /
    ((dLocalK P M) ^ 2 * (AdjoinRoot.mk P A + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P B)))

/-- First and second Double-Frobenius numerators over `K[X]`. -/
noncomputable def numDF1K (M F₀ W : K[X]) : K[X] :=
  Polynomial.X * (split1K F₀) ^ 2 * ((split1K F₀) ^ 4 + Polynomial.X * (split1K M) ^ 4) * W

noncomputable def numDF2K (M F₀ W : K[X]) : K[X] :=
  Polynomial.X ^ 2 * (split1K M) ^ 2 * ((split1K F₀) ^ 4 + Polynomial.X * (split1K M) ^ 4) * W ^ 2 +
    Polynomial.X * (split1K M) ^ 2 * (split1K F₀) ^ 2 * W

theorem phiDFK_eq_numDF (M F₀ W : K[X]) :
    phiDFK M F₀ W = resInfK (numDF1K M F₀ W) (M ^ 2) + resInfK (numDF2K M F₀ W) M := by
  unfold phiDFK numDF1K numDF2K; dsimp only
  have hd0 : F₀.derivative = (split1K F₀) ^ 2 := derivative_eq_split1K_sq F₀
  have hd1 : M.derivative = (split1K M) ^ 2 := derivative_eq_split1K_sq M
  rw [hd0, hd1, show ((split1K F₀) ^ 2) ^ 2 = (split1K F₀) ^ 4 by ring,
    show ((split1K M) ^ 2) ^ 2 = (split1K M) ^ 4 by ring]

/-- Bezout cofactor `bezoutCofK A B` with `B ∣ A * bezoutCofK A B - 1` when `IsCoprime A B`. -/
noncomputable def bezoutCofK (A B : K[X]) : K[X] :=
  if h : IsCoprime A B then Classical.choose h else 0

omit [Fintype K] [CharP K 2] in
theorem bezoutCofK_spec {A B : K[X]} (h : IsCoprime A B) : B ∣ A * bezoutCofK A B - 1 := by
  unfold bezoutCofK; rw [dite_eq_left h]
  obtain ⟨v, hv⟩ := Classical.choose_spec h
  refine ⟨-v, ?_⟩; linear_combination hv

/-- Local CRT pieces `crtFactor1K M P = P^{2 e_P}`, `crtFactor2K M P = P^{e_P}`, and `phiPK`. -/
noncomputable def crtFactor1K (M P : K[X]) : K[X] := P ^ (2 * multK M P)
noncomputable def crtFactor2K (M P : K[X]) : K[X] := P ^ (multK M P)

noncomputable def crtCof1K (M P : K[X]) : K[X] :=
  bezoutCofK (∏ Q ∈ (irredSuppK M).erase P, crtFactor1K M Q) (crtFactor1K M P)

noncomputable def crtCof2K (M P : K[X]) : K[X] :=
  bezoutCofK (∏ Q ∈ (irredSuppK M).erase P, crtFactor2K M Q) (crtFactor2K M P)

/-- Local CRT component `phiPK M F₀ W P ∈ K` of `phiDFK M F₀ W`. -/
noncomputable def phiPK (M F₀ W P : K[X]) : K :=
  resInfK (numDF1K M F₀ W * crtCof1K M P) (crtFactor1K M P) +
    resInfK (numDF2K M F₀ W * crtCof2K M P) (crtFactor2K M P)

omit [Fintype K] [CharP K 2] in
/-- General CRT split of `resInfK` over pairwise coprime monic factors. -/
theorem resInfK_crt_finset {ι : Type*} (S : Finset ι) (f : ι → K[X])
    (hmon : ∀ i ∈ S, (f i).Monic)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (f i) (f j)) (N : K[X]) :
    resInfK N (∏ i ∈ S, f i) =
      ∑ i ∈ S, resInfK (N * bezoutCofK (∏ j ∈ S.erase i, f j) (f i)) (f i) := by
  induction S using Finset.induction_on generalizing N with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact resInfK_eq_zero_of_deg_zero N Polynomial.natDegree_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set Q := ∏ j ∈ s, f j
    have ha_mon : (f a).Monic := hmon a (Finset.mem_insert_self a s)
    have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic s f (fun j hj => hmon j (Finset.mem_insert_of_mem hj))
    have hcop_aQ : IsCoprime (f a) Q :=
      IsCoprime.prod_right (fun j hj => hcop a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj)))
    have ⟨U, V, hbez⟩ := hcop_aQ
    rw [resInfK_coprime_split ha_mon.ne_zero hQ_mon.ne_zero hbez]
    have hterm_a : resInfK (N * V) (f a) =
        resInfK (N * bezoutCofK (∏ j ∈ (insert a s).erase a, f j) (f a)) (f a) := by
      rw [Finset.erase_insert ha]
      have hd1 : f a ∣ Q * V - 1 := ⟨-U, by linear_combination hbez⟩
      have hd2 : f a ∣ Q * bezoutCofK Q (f a) - 1 := bezoutCofK_spec hcop_aQ.symm
      have hdQ : f a ∣ Q * (V - bezoutCofK Q (f a)) := by
        rw [show Q * (V - bezoutCofK Q (f a)) = (Q * V - 1) - (Q * bezoutCofK Q (f a) - 1) by ring]
        exact dvd_sub hd1 hd2
      have hdv : f a ∣ V - bezoutCofK Q (f a) := hcop_aQ.dvd_of_dvd_mul_left hdQ
      exact resInfK_eq_of_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right hdv N)
    rw [hterm_a]; congr 1
    rw [ih (fun j hj => hmon j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij) (N * U)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hQ_i : (∏ j ∈ (insert a s).erase i, f j) = f a * ∏ j ∈ s.erase i, f j := by
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    have hcop_ia : IsCoprime (f a) (f i) := hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hia.symm
    have hcop_is : IsCoprime (∏ j ∈ s.erase i, f j) (f i) :=
      IsCoprime.prod_left (fun j hj => hcop j (Finset.mem_insert_of_mem (Finset.mem_erase.mp hj).2)
        i (Finset.mem_insert_of_mem hi) (Finset.mem_erase.mp hj).1)
    have hd_U : f i ∣ U * f a - 1 := by
      have hfiQ : f i ∣ Q := Finset.dvd_prod_of_mem f hi
      have h1 : Q ∣ U * f a - 1 := ⟨-V, by linear_combination hbez⟩
      exact dvd_trans hfiQ h1
    have hd_c1 : f i ∣ (∏ j ∈ s.erase i, f j) * bezoutCofK (∏ j ∈ s.erase i, f j) (f i) - 1 :=
      bezoutCofK_spec hcop_is
    have hd_c2 : f i ∣ (f a * ∏ j ∈ s.erase i, f j) * bezoutCofK (f a * ∏ j ∈ s.erase i, f j) (f i) - 1 :=
      bezoutCofK_spec (hcop_ia.mul_left hcop_is)
    rw [hQ_i, mul_assoc N U]
    have hdiff : f i ∣ (f a * ∏ j ∈ s.erase i, f j) *
        (U * bezoutCofK (∏ j ∈ s.erase i, f j) (f i) - bezoutCofK (f a * ∏ j ∈ s.erase i, f j) (f i)) := by
      have h1 : f i ∣ (f a * ∏ j ∈ s.erase i, f j) * (U * bezoutCofK (∏ j ∈ s.erase i, f j) (f i)) - 1 := by
        have heq : (f a * ∏ j ∈ s.erase i, f j) * (U * bezoutCofK (∏ j ∈ s.erase i, f j) (f i)) - 1 =
            (U * f a - 1) * ((∏ j ∈ s.erase i, f j) * bezoutCofK (∏ j ∈ s.erase i, f j) (f i)) +
            ((∏ j ∈ s.erase i, f j) * bezoutCofK (∏ j ∈ s.erase i, f j) (f i) - 1) := by ring
        rw [heq]; exact dvd_add (dvd_mul_of_dvd_left hd_U _) hd_c1
      rw [show (f a * ∏ j ∈ s.erase i, f j) *
          (U * bezoutCofK (∏ j ∈ s.erase i, f j) (f i) - bezoutCofK (f a * ∏ j ∈ s.erase i, f j) (f i)) =
          ((f a * ∏ j ∈ s.erase i, f j) * (U * bezoutCofK (∏ j ∈ s.erase i, f j) (f i)) - 1) -
          ((f a * ∏ j ∈ s.erase i, f j) * bezoutCofK (f a * ∏ j ∈ s.erase i, f j) (f i) - 1) by ring]
      exact dvd_sub h1 hd_c2
    have hdv := (hcop_ia.mul_left hcop_is).symm.dvd_of_dvd_mul_left hdiff
    exact resInfK_eq_of_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right hdv N)

/-- **CRT Split of `phiDFK M F₀ W`** across all monic irreducibles `P ∈ irredSuppK M`. -/
theorem phiDFK_crt_split {M F₀ W : K[X]} (hMm : M.Monic) :
    phiDFK M F₀ W = ∑ P ∈ irredSuppK M, phiPK M F₀ W P := by
  rw [phiDFK_eq_numDF]
  have hMprod2 : M = ∏ P ∈ irredSuppK M, crtFactor2K M P := monic_eq_prod_irredSuppK hMm
  have hMprod1 : M ^ 2 = ∏ P ∈ irredSuppK M, crtFactor1K M P := by
    conv_lhs => rw [hMprod2, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun P _ => by
      unfold crtFactor1K crtFactor2K; rw [← pow_mul, mul_comm])
  have hcopP : ∀ P ∈ irredSuppK M, ∀ Q ∈ irredSuppK M, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
        (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
  have h1 := resInfK_crt_finset (irredSuppK M) (crtFactor1K M)
    (fun P hP => (monic_of_mem_irredSuppK hP).pow _)
    (fun P hP Q hQ hne => ((hcopP P hP Q hQ hne).pow_left).pow_right) (numDF1K M F₀ W)
  have h2 := resInfK_crt_finset (irredSuppK M) (crtFactor2K M)
    (fun P hP => (monic_of_mem_irredSuppK hP).pow _)
    (fun P hP Q hQ hne => ((hcopP P hP Q hQ hne).pow_left).pow_right) (numDF2K M F₀ W)
  calc resInfK (numDF1K M F₀ W) (M ^ 2) + resInfK (numDF2K M F₀ W) M
      = resInfK (numDF1K M F₀ W) (∏ i ∈ irredSuppK M, crtFactor1K M i) +
          resInfK (numDF2K M F₀ W) (∏ i ∈ irredSuppK M, crtFactor2K M i) := by rw [← hMprod1, ← hMprod2]
    _ = ∑ P ∈ irredSuppK M, phiPK M F₀ W P := by
        rw [h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by unfold phiPK crtCof1K crtCof2K; convert rfl)

omit [Fintype K] in
private theorem derivative_sq_char2_K (f : K[X]) : (f ^ 2).derivative = 0 := by
  rw [sq, Polynomial.derivative_mul, mul_comm f.derivative f, add_self_polyK]

/-- Characteristic-2 integration by parts for `resInfK`: `resInfK N (P²) = resInfK (N' * U₀) P`
when `P ∣ P' * U₀ - 1`. -/
theorem resInfK_sq_ibp {P N U₀ : K[X]} (hPm : P.Monic) (hU : P ∣ P.derivative * U₀ - 1) :
    resInfK N (P ^ 2) = resInfK (N.derivative * U₀) P := by
  by_cases hP1 : 1 ≤ P.natDegree
  · obtain ⟨k, hk⟩ := hU
    have hPU : P.derivative * U₀ = 1 + P * k := by linear_combination hk
    have hcop : IsCoprime P.derivative P := ⟨U₀, -k, by linear_combination hk⟩
    have hP'' : P.derivative.derivative = 0 := by
      rw [show P.derivative = (split1K P) ^ 2 from derivative_eq_split1K_sq P, derivative_sq_char2_K]
    have hder_eq : P.derivative * U₀.derivative = P.derivative * k + P * k.derivative := by
      have h := congrArg Polynomial.derivative hPU
      rw [Polynomial.derivative_mul, hP'', zero_mul, zero_add, Polynomial.derivative_add,
        Polynomial.derivative_one, zero_add, Polynomial.derivative_mul] at h
      exact h
    have hPdvd_sum : P ∣ U₀.derivative + k := by
      have h1 : P ∣ P.derivative * (U₀.derivative + k) := by
        refine ⟨k.derivative, ?_⟩
        calc P.derivative * (U₀.derivative + k)
            = P.derivative * U₀.derivative + P.derivative * k := by ring
          _ = (P.derivative * k + P * k.derivative) + P.derivative * k := by rw [hder_eq]
          _ = P * k.derivative + (P.derivative * k + P.derivative * k) := by ring
          _ = P * k.derivative := by rw [add_self_polyK, add_zero]
      exact hcop.symm.dvd_of_dvd_mul_left h1
    have hder0 : resInfK ((N * U₀).derivative * P - (N * U₀) * P.derivative) (P ^ 2) = 0 := by
      have h1 := Char2Chowla.Part11.resInf_derivative_sq_eq_zero_char2 hPm hP1 (U := N * U₀) (V := P)
      rw [← resInfK_of_monic _ (hPm.pow 2), ← sub_eq_add_polyK] at h1
      exact h1
    have hexp : (N * U₀).derivative * P - (N * U₀) * P.derivative =
        (N.derivative * U₀ + N * (U₀.derivative + k)) * P + N := by
      rw [Polynomial.derivative_mul, sub_eq_add_polyK]
      calc (N.derivative * U₀ + N * U₀.derivative) * P + N * U₀ * P.derivative
          = (N.derivative * U₀ + N * U₀.derivative) * P + N * (P.derivative * U₀) := by ring
        _ = (N.derivative * U₀ + N * U₀.derivative) * P + N * (1 + P * k) := by rw [hPU]
        _ = (N.derivative * U₀ + N * (U₀.derivative + k)) * P + N := by ring
    rw [hexp, resInfK_add_left, sq P, resInfK_mul_right _ hPm.ne_zero hPm.ne_zero, ← sq P,
      resInfK_add_left, resInfK_eq_zero_of_dvd (dvd_mul_of_dvd_right hPdvd_sum N), add_zero] at hder0
    exact ((add_eq_zero_iff_eq_K (K := K)).mp hder0).symm
  · have hP0 : P.natDegree = 0 := by omega
    rw [resInfK_eq_zero_of_deg_zero N (by rw [hPm.natDegree_pow, hP0]),
      resInfK_eq_zero_of_deg_zero _ hP0]

omit [Fintype K] in
theorem resInfK_eq_trEF2 {P : K[X]} (_hPm : P.Monic) [Fact (Irreducible P)]
    (hD : AdjoinRoot.mk P P.derivative ≠ 0) (N : K[X]) :
    trK (resInfK N P) = trEF2 P (AdjoinRoot.mk P N / AdjoinRoot.mk P P.derivative) := by
  obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective (AdjoinRoot.mk P N / AdjoinRoot.mk P P.derivative)
  rw [← hA, trEF2_mk]
  have hdvd : P ∣ A * P.derivative - N := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, hA, div_mul_cancel₀ _ hD, sub_self]
  rw [resInfK_eq_of_dvd_sub hdvd]

theorem resInfK_sq_eq_trEF2 {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    (hD : AdjoinRoot.mk P P.derivative ≠ 0) (N : K[X]) :
    trK (resInfK N (P ^ 2)) =
      trEF2 P (AdjoinRoot.mk P N.derivative / (AdjoinRoot.mk P P.derivative) ^ 2) := by
  have hIrr : Irreducible P := Fact.out
  have hnotdvd : ¬ P ∣ P.derivative := fun hd => hD (AdjoinRoot.mk_eq_zero.mpr hd)
  have hcop : IsCoprime P.derivative P := (hIrr.coprime_iff_not_dvd.mpr hnotdvd).symm
  obtain ⟨U₀, V₀, hbez⟩ := hcop
  have hU : P ∣ P.derivative * U₀ - 1 := ⟨-V₀, by linear_combination hbez⟩
  rw [resInfK_sq_ibp hPm hU, resInfK_eq_trEF2 hPm hD]
  congr 1
  have hDU : AdjoinRoot.mk P P.derivative * AdjoinRoot.mk P U₀ = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr hU
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h; exact h
  rw [map_mul, div_eq_iff hD, div_eq_mul_inv]
  have hUeq : AdjoinRoot.mk P U₀ = (AdjoinRoot.mk P P.derivative)⁻¹ := by
    apply mul_left_cancel₀ hD; rw [hDU, mul_inv_cancel₀ hD]
  rw [hUeq]; field_simp [hD]

theorem derivative_numDF1K (M F₀ W : K[X]) :
    (numDF1K M F₀ W).derivative =
      (split1K F₀) ^ 6 * W +
        Polynomial.X * (split1K F₀) ^ 2 * ((split1K F₀) ^ 4 + Polynomial.X * (split1K M) ^ 4) *
          W.derivative := by
  set B := split1K F₀
  set D1 := split1K M
  have hderA : (Polynomial.X * B ^ 2 * (B ^ 4 + Polynomial.X * D1 ^ 4)).derivative = B ^ 6 := by
    have e1 : (Polynomial.X * B ^ 2).derivative = B ^ 2 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, derivative_sq_char2_K,
        mul_zero, add_zero]
    have e2 : (B ^ 4 + Polynomial.X * D1 ^ 4).derivative = D1 ^ 4 := by
      rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        show B ^ 4 = (B ^ 2) ^ 2 by ring, derivative_sq_char2_K,
        show D1 ^ 4 = (D1 ^ 2) ^ 2 by ring, derivative_sq_char2_K,
        mul_zero, zero_add, add_zero]
    rw [Polynomial.derivative_mul, e1, e2]
    calc B ^ 2 * (B ^ 4 + Polynomial.X * D1 ^ 4) + Polynomial.X * B ^ 2 * D1 ^ 4
        = B ^ 6 + (Polynomial.X * B ^ 2 * D1 ^ 4 + Polynomial.X * B ^ 2 * D1 ^ 4) := by ring
      _ = B ^ 6 := by rw [add_self_polyK, add_zero]
  unfold numDF1K; rw [Polynomial.derivative_mul, hderA]

/-- Algebraic core of the pure-cube law in any char-2 field `E` with `trE (z²) = trE z`. -/
private theorem pure_cube_trace_reduction {E : Type*} [Field E] [CharP E 2]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z)
    {σ b d u : E} (hd : d ≠ 0) (hu : u ≠ 0) :
    let t := σ ^ 4
    let w := (u ^ 2)⁻¹
    let wd := b ^ 2 * w ^ 2
    let L := (b ^ 6 * w + t * b ^ 2 * (b ^ 4 + t * d ^ 4) * wd) * (d ^ 4)⁻¹ +
      (t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * w ^ 2 + t * d ^ 2 * b ^ 2 * w) * (d ^ 2)⁻¹
    trE L = trE ((b + σ * d) ^ 3 / (d ^ 2 * u)) := by
  intro t w wd L
  set S := b ^ 3 / (d ^ 2 * u) + σ ^ 2 * b / u +
    (σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) / (d ^ 2 * u ^ 2)
  have hLS : L = S ^ 2 := by
    have h2 : (2 : E) = 0 := two_eq_zero_K
    have hK : u ^ 4 * d ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 4 hd)
    apply mul_right_cancel₀ hK
    have hL : L * (u ^ 4 * d ^ 4) =
        b ^ 6 * u ^ 2 + σ ^ 4 * b ^ 8 + σ ^ 12 * d ^ 8 + σ ^ 4 * b ^ 2 * u ^ 2 * d ^ 4 := by
      dsimp only [L, wd, w, t]
      field_simp [hd, hu]
      linear_combination (b ^ 4 * σ ^ 8 * d ^ 4) * h2
    have hS : S ^ 2 * (u ^ 4 * d ^ 4) =
        b ^ 6 * u ^ 2 + σ ^ 4 * b ^ 8 + σ ^ 12 * d ^ 8 + σ ^ 4 * b ^ 2 * u ^ 2 * d ^ 4 := by
      dsimp only [S]
      rw [CharTwo.add_sq, CharTwo.add_sq]
      field_simp [hd, hu]
      linear_combination (b ^ 4 * d ^ 4 * σ ^ 8) * h2
    rw [hL, hS]
  rw [hLS, htr_sq]
  -- S + (b + σ d)³ / (d² u) = (z₁² + z₁) + (z₂² + z₂)
  set z₁ := σ * b ^ 2 / (d * u)
  set z₂ := σ ^ 3 * d / u
  have hdiff : S = (b + σ * d) ^ 3 / (d ^ 2 * u) + (z₁ ^ 2 + z₁) + (z₂ ^ 2 + z₂) := by
    have h2 : (2 : E) = 0 := two_eq_zero_K
    dsimp only [S, z₁, z₂]
    field_simp [hd, hu]
    linear_combination -(2 * b ^ 2 * σ * d * u + b * σ ^ 2 * d ^ 2 * u + σ ^ 3 * d ^ 3 * u) * h2
  have h0 : ∀ z : E, trE (z ^ 2 + z) = 0 := fun z => by
    rw [map_add, htr_sq]; exact CharTwo.add_self_eq_zero _
  rw [hdiff, map_add, map_add, h0 z₁, h0 z₂, add_zero, add_zero]

/-- **Local Pure-Cube Law over `K[X]`**: at any simple prime `P ∥ M` (`M` monic),
`trK (phiPK M F₀ W P) = localPhiSimpleK P M (split0K F₀) (split1K F₀)`. -/
theorem trK_phiPK_eq_localPhiSimpleK {M F₀ W P : K[X]} (hMm : M.Monic)
    (hPsq : P ∈ irredSuppK (sqfreePartK M)) (hP : P.Monic)
    (hW : M ^ 2 ∣ F₀ * W - 1)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    trK (phiPK M F₀ W P) = localPhiSimpleK P M (split0K F₀) (split1K F₀) := by
  have hIrr : Irreducible P := Fact.out
  have hPrime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hPmem : P ∈ irredSuppK M := (mem_irredSuppK_sqfreePartK.mp hPsq).1
  have hm1 : multK M P = 1 := (mem_irredSuppK_sqfreePartK.mp hPsq).2
  have hP1 : P ∣ M := (dvd_iff_multK_pos hP hPrime hMm.ne_zero).mpr (by omega)
  have hP2 : ¬ P ^ 2 ∣ M := fun h => by
    have := (pow_dvd_iff_multK_le hP hPrime hMm.ne_zero 2).mp h; omega
  have hcf1 : crtFactor1K M P = P ^ 2 := by unfold crtFactor1K; rw [hm1, mul_one]
  have hcf2 : crtFactor2K M P = P := by unfold crtFactor2K; rw [hm1, pow_one]
  set Q := M /ₘ P
  have hMQ : M = P * Q := by
    have h := Polynomial.modByMonic_add_div M P
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr hP1, zero_add] at h; exact h.symm
  have hnPQ : ¬ P ∣ Q := fun ⟨t, ht⟩ => hP2 ⟨t, by rw [hMQ, ht]; ring⟩
  have hprod2 : (∏ j ∈ (irredSuppK M).erase P, crtFactor2K M j) = Q := by
    have hmul := (Finset.mul_prod_erase (irredSuppK M) (crtFactor2K M) hPmem).symm
    have hMprod : (∏ j ∈ irredSuppK M, crtFactor2K M j) = M := (monic_eq_prod_irredSuppK hMm).symm
    rw [hMprod, hcf2] at hmul
    exact mul_left_cancel₀ hP.ne_zero (hmul.symm.trans hMQ)
  have hprod1 : (∏ j ∈ (irredSuppK M).erase P, crtFactor1K M j) = Q ^ 2 := by
    have hsq : ∀ j, crtFactor1K M j = (crtFactor2K M j) ^ 2 := fun j => by
      unfold crtFactor1K crtFactor2K; rw [mul_comm 2, pow_mul]
    rw [Finset.prod_congr rfl (fun j _ => hsq j), Finset.prod_pow, hprod2]
  have hcopPQ : IsCoprime Q P := (hIrr.coprime_iff_not_dvd.mpr hnPQ).symm
  set c₁ := crtCof1K M P
  set c₂ := crtCof2K M P
  have hcof1 : P ^ 2 ∣ Q ^ 2 * c₁ - 1 := by
    have h := bezoutCofK_spec ((hcopPQ.pow_left (m := 2)).pow_right (n := 2))
    simpa [c₁, crtCof1K, hcf1, hprod1] using h
  have hcof2 : P ∣ Q * c₂ - 1 := by
    have h := bezoutCofK_spec hcopPQ
    simpa [c₂, crtCof2K, hcf2, hprod2] using h
  have hdc₁ : P ∣ c₁.derivative := by
    obtain ⟨k, hk⟩ := hcof1
    have hder := congrArg Polynomial.derivative (show Q ^ 2 * c₁ = 1 + P ^ 2 * k by linear_combination hk)
    rw [Polynomial.derivative_mul, derivative_sq_char2_K, zero_mul, zero_add, Polynomial.derivative_add,
      Polynomial.derivative_one, zero_add, Polynomial.derivative_mul, derivative_sq_char2_K,
      zero_mul, zero_add] at hder
    have hdvd : P ∣ Q ^ 2 * c₁.derivative := ⟨P * k.derivative, by rw [hder]; ring⟩
    exact (hcopPQ.pow_left (m := 2)).symm.dvd_of_dvd_mul_left hdvd
  have hD : AdjoinRoot.mk P P.derivative ≠ 0 := by
    intro hz
    have hPdP' : P ∣ P.derivative := AdjoinRoot.mk_eq_zero.mp hz
    have hP'0 : P.derivative ≠ 0 := by
      intro h0
      have hB0 : split1K P = 0 := sq_eq_zero_iff.mp (by rw [← derivative_eq_split1K_sq, h0])
      have hPsq : P = split0K P * split0K P := by
        have h := frobenius_split_exists_K P
        rw [hB0, zero_pow (by decide), mul_zero, add_zero, sq] at h; exact h
      exact hIrr.not_isUnit (hPsq ▸ ((hIrr.isUnit_or_isUnit hPsq).elim id id).mul
        ((hIrr.isUnit_or_isUnit hPsq).elim id id))
    have hlt := Polynomial.natDegree_derivative_lt (Irreducible.natDegree_pos hIrr).ne'
    have hle := Polynomial.natDegree_le_of_dvd hPdP' hP'0
    omega
  set d := dLocalK P M
  set σ := sigmaRootK P
  set Dm := AdjoinRoot.mk P P.derivative
  set b := AdjoinRoot.mk P (split1K F₀)
  set u := AdjoinRoot.mk P (split0K F₀) + σ ^ 2 * b
  have hd : d ≠ 0 := dLocalK_ne_zero hP1 hP2
  have hd2 : d ^ 2 = Dm * AdjoinRoot.mk P Q := by
    calc d ^ 2 = AdjoinRoot.mk P ((split1K M) ^ 2) := by rw [map_pow]; rfl
      _ = AdjoinRoot.mk P (P * Q).derivative := by rw [← derivative_eq_split1K_sq, ← hMQ]
      _ = Dm * AdjoinRoot.mk P Q := by
        rw [Polynomial.derivative_mul, map_add, map_mul, map_mul,
          AdjoinRoot.mk_self, zero_mul, add_zero]
  have hc₁div : AdjoinRoot.mk P c₁ / Dm ^ 2 = (d ^ 4)⁻¹ := by
    have hQ2c₁ : (AdjoinRoot.mk P Q) ^ 2 * AdjoinRoot.mk P c₁ = 1 := by
      have h := AdjoinRoot.mk_eq_zero.mpr (dvd_trans ⟨P, sq P⟩ hcof1)
      rw [map_sub, map_mul, map_pow, map_one, sub_eq_zero] at h; exact h
    have hrel : d ^ 4 * AdjoinRoot.mk P c₁ = Dm ^ 2 := by
      calc d ^ 4 * AdjoinRoot.mk P c₁ = (Dm * AdjoinRoot.mk P Q) ^ 2 * AdjoinRoot.mk P c₁ := by rw [← hd2]; ring
        _ = Dm ^ 2 * ((AdjoinRoot.mk P Q) ^ 2 * AdjoinRoot.mk P c₁) := by ring
        _ = Dm ^ 2 := by rw [hQ2c₁, mul_one]
    rw [div_eq_iff (pow_ne_zero 2 hD)]
    apply mul_left_cancel₀ (pow_ne_zero 4 hd)
    rw [hrel, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hd), one_mul]
  have hc₂div : AdjoinRoot.mk P c₂ / Dm = (d ^ 2)⁻¹ := by
    have hQc₂ : AdjoinRoot.mk P Q * AdjoinRoot.mk P c₂ = 1 := by
      have h := AdjoinRoot.mk_eq_zero.mpr hcof2
      rw [map_sub, map_mul, map_one, sub_eq_zero] at h; exact h
    have hrel : d ^ 2 * AdjoinRoot.mk P c₂ = Dm := by
      rw [hd2, mul_assoc, hQc₂, mul_one]
    rw [div_eq_iff hD]
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    rw [hrel, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hd), one_mul]
  have hu2 : u ^ 2 = AdjoinRoot.mk P F₀ := etaLocalK_sq P F₀
  have hu2w : u ^ 2 * AdjoinRoot.mk P W = 1 := by
    have hPw : P ∣ F₀ * W - 1 := dvd_trans (dvd_trans hP1 (by rw [sq]; exact dvd_mul_right M M)) hW
    have h := AdjoinRoot.mk_eq_zero.mpr hPw
    rw [map_sub, map_mul, map_one, sub_eq_zero, ← hu2] at h; exact h
  have hu : u ≠ 0 := fun h0 => zero_ne_one (by rw [h0, zero_pow (by decide), zero_mul] at hu2w; exact hu2w)
  have hw : AdjoinRoot.mk P W = (u ^ 2)⁻¹ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    rw [hu2w, mul_inv_cancel₀ (pow_ne_zero 2 hu)]
  have hwd : AdjoinRoot.mk P W.derivative = b ^ 2 * (AdjoinRoot.mk P W) ^ 2 := by
    obtain ⟨k, hk⟩ := hW
    have hder := congrArg Polynomial.derivative (show F₀ * W = 1 + M ^ 2 * k by linear_combination hk)
    rw [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
      Polynomial.derivative_mul, derivative_sq_char2_K, zero_mul, zero_add] at hder
    have hmk := congrArg (AdjoinRoot.mk P) hder
    rw [map_add, map_mul, map_mul, map_mul, map_pow, AdjoinRoot.mk_eq_zero.mpr hP1,
      zero_pow (by decide), zero_mul, derivative_eq_split1K_sq, map_pow, ← hu2] at hmk
    have heq : u ^ 2 * AdjoinRoot.mk P W.derivative = b ^ 2 * AdjoinRoot.mk P W :=
      ((add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp hmk).symm
    calc AdjoinRoot.mk P W.derivative = AdjoinRoot.mk P W * (u ^ 2 * AdjoinRoot.mk P W.derivative) := by
          rw [← mul_assoc, mul_comm _ (u ^ 2), hu2w, one_mul]
      _ = b ^ 2 * (AdjoinRoot.mk P W) ^ 2 := by rw [heq]; ring
  -- Evaluate trK (phiPK M F₀ W P) via resInfK_sq_eq_trEF2 and resInfK_eq_trEF2
  unfold phiPK
  rw [map_add, hcf1, hcf2, resInfK_sq_eq_trEF2 hP hD, resInfK_eq_trEF2 hP hD]
  have hmk1 : AdjoinRoot.mk P (numDF1K M F₀ W * c₁).derivative =
      AdjoinRoot.mk P (numDF1K M F₀ W).derivative * AdjoinRoot.mk P c₁ := by
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul,
      AdjoinRoot.mk_eq_zero.mpr hdc₁, mul_zero, add_zero]
  rw [hmk1, map_mul, mul_div_assoc, mul_div_assoc, hc₁div, hc₂div,
    derivative_numDF1K, show numDF2K M F₀ W =
      Polynomial.X ^ 2 * (split1K M) ^ 2 * ((split1K F₀) ^ 4 + Polynomial.X * (split1K M) ^ 4) * W ^ 2 +
        Polynomial.X * (split1K M) ^ 2 * (split1K F₀) ^ 2 * W from rfl]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
  rw [hwd, hw, ← map_add]
  exact pure_cube_trace_reduction (trEF2 P) (trEF2_sq P hP) (σ := σ) (b := b) hd hu

end LocalPureCube

/-! ## §3. Frobenius-Norm Subspaces `subBoxK`, `frobNormSubspaceK` & 3-Step Cubic Annihilation -/

section CubicAnnihilation

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Frobenius-norm map `N(δA, δB) = δA² + X δB²` on `K[X] × K[X]`. -/
noncomputable def frobNormMapK (δ : K[X] × K[X]) : K[X] :=
  δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2

/-- Inverse Frobenius splitting pair `F ↦ (split0K F, split1K F)`. -/
noncomputable def splitPairK (F : K[X]) : K[X] × K[X] :=
  (split0K F, split1K F)

omit [Fintype K] [CharP K 2] in
theorem frobNormMapK_zero : frobNormMapK (0 : K[X] × K[X]) = 0 := by simp [frobNormMapK]

omit [Fintype K] in
theorem frobNormMapK_add (δ₁ δ₂ : K[X] × K[X]) :
    frobNormMapK (δ₁ + δ₂) = frobNormMapK δ₁ + frobNormMapK δ₂ := by
  simp only [frobNormMapK, Prod.fst_add, Prod.snd_add, CharTwo.add_sq]; ring

omit [Fintype K] in
theorem frobNormMapK_sub (δ₁ δ₂ : K[X] × K[X]) :
    frobNormMapK (δ₁ - δ₂) = frobNormMapK δ₁ + frobNormMapK δ₂ := by
  have hsub : δ₁ - δ₂ = δ₁ + δ₂ := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, sub_eq_add_polyK]
  rw [hsub, frobNormMapK_add]

theorem frobNormMapK_splitPairK (F : K[X]) : frobNormMapK (splitPairK F) = F :=
  (frobenius_split_exists_K F).symm

theorem splitPairK_frobNormMapK (δ : K[X] × K[X]) : splitPairK (frobNormMapK δ) = δ := by
  have h := (frobenius_split_exists_K (frobNormMapK δ)).symm
  obtain ⟨h1, h2⟩ := frobenius_split_unique_K h
  exact Prod.ext h1 h2

theorem frobNormMapK_injective : Function.Injective (frobNormMapK (K := K)) := by
  intro δ₁ δ₂ h; have := congrArg splitPairK h
  rwa [splitPairK_frobNormMapK, splitPairK_frobNormMapK] at this

theorem splitPairK_injective : Function.Injective (splitPairK (K := K)) := by
  intro F G h; have := congrArg frobNormMapK h
  rwa [frobNormMapK_splitPairK, frobNormMapK_splitPairK] at this

theorem splitPairK_add (F G : K[X]) : splitPairK (F + G) = splitPairK F + splitPairK G := by
  apply frobNormMapK_injective
  rw [frobNormMapK_add, frobNormMapK_splitPairK, frobNormMapK_splitPairK, frobNormMapK_splitPairK]

/-- Affine sub-box `x₀ + (degreeLT K α × degreeLT K β)`. -/
noncomputable def subBoxK (α β : ℕ) (x₀ : K[X] × K[X]) : Finset (K[X] × K[X]) :=
  letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  letI : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  (Finset.univ : Finset (Polynomial.degreeLT K α × Polynomial.degreeLT K β)).image
    (fun p => (x₀.1 + p.1.1, x₀.2 + p.2.1))

theorem mem_subBoxK_iff {α β : ℕ} {x₀ x : K[X] × K[X]} :
    x ∈ subBoxK α β x₀ ↔
      x.1 + x₀.1 ∈ Polynomial.degreeLT K α ∧ x.2 + x₀.2 ∈ Polynomial.degreeLT K β := by
  unfold subBoxK
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, hab⟩
    have h1 : x.1 = x₀.1 + a.1 := (congrArg Prod.fst hab).symm
    have h2 : x.2 = x₀.2 + b.1 := (congrArg Prod.snd hab).symm
    have ha : x.1 + x₀.1 = a.1 := by
      rw [h1]; calc x₀.1 + a.1 + x₀.1 = a.1 + (x₀.1 + x₀.1) := by ring
        _ = a.1 := by rw [add_self_polyK, add_zero]
    have hb : x.2 + x₀.2 = b.1 := by
      rw [h2]; calc x₀.2 + b.1 + x₀.2 = b.1 + (x₀.2 + x₀.2) := by ring
        _ = b.1 := by rw [add_self_polyK, add_zero]
    exact ⟨ha ▸ a.2, hb ▸ b.2⟩
  · rintro ⟨ha, hb⟩
    refine ⟨⟨x.1 + x₀.1, ha⟩, ⟨x.2 + x₀.2, hb⟩, Prod.ext ?_ ?_⟩
    · calc x₀.1 + (x.1 + x₀.1) = x.1 + (x₀.1 + x₀.1) := by ring
        _ = x.1 := by rw [add_self_polyK, add_zero]
    · calc x₀.2 + (x.2 + x₀.2) = x.2 + (x₀.2 + x₀.2) := by ring
        _ = x.2 := by rw [add_self_polyK, add_zero]

omit [CharP K 2] in
theorem card_subBoxK (α β : ℕ) (x₀ : K[X] × K[X]) :
    (subBoxK α β x₀).card = qK K ^ (α + β) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  unfold subBoxK
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, card_degreeLTK, pow_add]
  · intro p q hpq
    exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
      (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))

theorem mem_subBoxK_zero_iff_frobNormMapK_mem {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (δ : K[X] × K[X]) :
    δ ∈ subBoxK α β 0 ↔ frobNormMapK δ ∈ Polynomial.degreeLT K (α + β) := by
  rw [mem_subBoxK_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Polynomial.mem_degreeLT,
    Polynomial.degree_lt_iff_coeff_zero]
  have h1 : ∀ j, (frobNormMapK δ).coeff (2 * j) = (δ.1.coeff j) ^ 2 := fun j => by
    have := coeff_split0K (frobNormMapK δ) j
    have hs : split0K (frobNormMapK δ) = δ.1 := congrArg Prod.fst (splitPairK_frobNormMapK δ)
    rw [hs] at this
    calc (frobNormMapK δ).coeff (2 * j) = (sqrtK ((frobNormMapK δ).coeff (2 * j))) ^ 2 := (sq_sqrtK _).symm
      _ = (δ.1.coeff j) ^ 2 := by rw [← this]
  have h2 : ∀ j, (frobNormMapK δ).coeff (2 * j + 1) = (δ.2.coeff j) ^ 2 := fun j => by
    have := coeff_split1K (frobNormMapK δ) j
    have hs : split1K (frobNormMapK δ) = δ.2 := congrArg Prod.snd (splitPairK_frobNormMapK δ)
    rw [hs] at this
    calc (frobNormMapK δ).coeff (2 * j + 1) = (sqrtK ((frobNormMapK δ).coeff (2 * j + 1))) ^ 2 := (sq_sqrtK _).symm
      _ = (δ.2.coeff j) ^ 2 := by rw [← this]
  constructor
  · rintro ⟨hA, hB⟩ k hk
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by ring, h1, hA j (by omega), zero_pow (by decide)]
    · rw [h2, hB j (by omega), zero_pow (by decide)]
  · intro hF
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · exact sq_eq_zero_iff.mp ((h1 j).symm.trans (hF (2 * j) (by omega)))
    · exact sq_eq_zero_iff.mp ((h2 j).symm.trans (hF (2 * j + 1) (by omega)))

/-- Frobenius-norm subspace `Y_FN(B) ⊆ subBoxK α β 0`. -/
noncomputable def frobNormSubspaceK (α β : ℕ) (B : K[X]) : Finset (K[X] × K[X]) :=
  letI : Fintype (Polynomial.degreeLT K (α + β - B.natDegree)) := fintypeDegreeLTK K _
  (Finset.univ : Finset (Polynomial.degreeLT K (α + β - B.natDegree))).image
    (fun w => splitPairK (B * w.1))

theorem mem_frobNormSubspaceK_iff {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {B : K[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β) (δ : K[X] × K[X]) :
    δ ∈ frobNormSubspaceK α β B ↔ δ ∈ subBoxK α β 0 ∧ B ∣ frobNormMapK δ := by
  let _ : Fintype (Polynomial.degreeLT K (α + β - B.natDegree)) := fintypeDegreeLTK K _
  unfold frobNormSubspaceK
  rw [Finset.mem_image, mem_subBoxK_zero_iff_frobNormMapK_mem hbal]
  constructor
  · rintro ⟨w, _, rfl⟩
    rw [frobNormMapK_splitPairK]
    refine ⟨?_, dvd_mul_right B w.1⟩
    by_cases hw : w.1 = 0
    · rw [hw, mul_zero]; exact Submodule.zero_mem _
    · refine mem_degreeLTK_of_natDegree_lt ?_
      rw [Polynomial.natDegree_mul hBm.ne_zero hw]
      have hwd : w.1.natDegree < α + β - B.natDegree := natDegree_lt_of_mem_degreeLTK w.2 hw
      omega
  · rintro ⟨hmem, ⟨w, hw⟩⟩
    have hwmem : w ∈ Polynomial.degreeLT K (α + β - B.natDegree) := by
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · refine mem_degreeLTK_of_natDegree_lt ?_
        have hnat : B.natDegree + w.natDegree < α + β := by
          have hlt := natDegree_lt_of_mem_degreeLTK hmem (hw ▸ mul_ne_zero hBm.ne_zero hw0)
          rwa [hw, Polynomial.natDegree_mul hBm.ne_zero hw0] at hlt
        omega
    exact ⟨⟨w, hwmem⟩, Finset.mem_univ _, by rw [← hw, splitPairK_frobNormMapK]⟩

theorem frobNormSubspaceK_subset_subBoxK {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {B : K[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β) :
    frobNormSubspaceK α β B ⊆ subBoxK α β 0 :=
  fun _ h => ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h).1

/-- Exact cardinality identity `|Y_FN(B)| = q^{α + β - deg B}`. -/
theorem card_frobNormSubspaceK {α β : ℕ} (_hbal : α = β ∨ α = β + 1)
    {B : K[X]} (hBm : B.Monic) (_hBd : B.natDegree ≤ α + β) :
    (frobNormSubspaceK α β B).card = qK K ^ (α + β - B.natDegree) := by
  let _ : Fintype (Polynomial.degreeLT K (α + β - B.natDegree)) := fintypeDegreeLTK K _
  unfold frobNormSubspaceK
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, card_degreeLTK]
  · intro w₁ w₂ hw; exact Subtype.ext (mul_left_cancel₀ hBm.ne_zero (splitPairK_injective hw))

/-- Every residue class of `frobNormMapK x mod P` on `subBoxK α β x₀` has cardinality
`q^{α + β - deg P}` whenever `deg P ≤ α + β`. -/
theorem card_subBoxK_filter_dvd {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X]) {P : K[X]} (hPm : P.Monic)
    (hPd : P.natDegree ≤ α + β) (r : K[X]) :
    ((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK x + r)).card =
      qK K ^ (α + β - P.natDegree) := by
  set c : K[X] := (frobNormMapK x₀ + r) %ₘ P
  have hc_mem : c ∈ Polynomial.degreeLT K (α + β) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hP1 : P = 1
    · rw [show c = 0 by simp [c, hP1], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hlt : c.natDegree < α + β :=
        lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt (frobNormMapK x₀ + r) hPm hP1) hPd
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt)
  have hc_dvd : P ∣ frobNormMapK x₀ + r + c := by
    have hdiv := Polynomial.modByMonic_add_div (frobNormMapK x₀ + r) P
    refine ⟨(frobNormMapK x₀ + r) /ₘ P, ?_⟩
    calc frobNormMapK x₀ + r + c = (c + P * ((frobNormMapK x₀ + r) /ₘ P)) + c := by
            conv_lhs => rw [← hdiv]
      _ = (c + c) + P * ((frobNormMapK x₀ + r) /ₘ P) := by ring
      _ = P * ((frobNormMapK x₀ + r) /ₘ P) := by rw [add_self_polyK, zero_add]
  let g : (K[X] × K[X]) → (K[X] × K[X]) := fun δ => x₀ + splitPairK c + δ
  have hbij : (subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK x + r) =
      (frobNormSubspaceK α β P).image g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_subBoxK_iff,
      mem_frobNormSubspaceK_iff hbal hPm hPd]
    have hsc : splitPairK c ∈ subBoxK α β 0 :=
      (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr (by rwa [frobNormMapK_splitPairK])
    have hsc_mem := mem_subBoxK_iff.mp hsc
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at hsc_mem
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hdvd⟩
      refine ⟨x + x₀ + splitPairK c, ⟨?_, ?_⟩, ?_⟩
      · simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add]
        exact ⟨add_mem hx1 hsc_mem.1, add_mem hx2 hsc_mem.2⟩
      · rw [frobNormMapK_add, frobNormMapK_add, frobNormMapK_splitPairK]
        have hsum : frobNormMapK x + frobNormMapK x₀ + c =
            (frobNormMapK x + r) + (frobNormMapK x₀ + r + c) := by
          calc frobNormMapK x + frobNormMapK x₀ + c
              = frobNormMapK x + frobNormMapK x₀ + c + (r + r) := by rw [add_self_polyK, add_zero]
            _ = (frobNormMapK x + r) + (frobNormMapK x₀ + r + c) := by ring
        rw [hsum]; exact dvd_add hdvd hc_dvd
      · dsimp only [g]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add]
          calc x₀.1 + (splitPairK c).1 + (x.1 + x₀.1 + (splitPairK c).1)
              = x.1 + (x₀.1 + x₀.1) + ((splitPairK c).1 + (splitPairK c).1) := by ring
            _ = x.1 := by simp [add_self_polyK]
        · simp only [Prod.snd_add]
          calc x₀.2 + (splitPairK c).2 + (x.2 + x₀.2 + (splitPairK c).2)
              = x.2 + (x₀.2 + x₀.2) + ((splitPairK c).2 + (splitPairK c).2) := by ring
            _ = x.2 := by simp [add_self_polyK]
    · rintro ⟨δ, ⟨hδ0, hδP⟩, rfl⟩
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at hδ0
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp only [g]; simp only [Prod.fst_add]
        have heq : x₀.1 + (splitPairK c).1 + δ.1 + x₀.1 = (splitPairK c).1 + δ.1 := by
          calc x₀.1 + (splitPairK c).1 + δ.1 + x₀.1 = (splitPairK c).1 + δ.1 + (x₀.1 + x₀.1) := by ring
            _ = (splitPairK c).1 + δ.1 := by rw [add_self_polyK, add_zero]
        rw [heq]; exact add_mem hsc_mem.1 hδ0.1
      · dsimp only [g]; simp only [Prod.snd_add]
        have heq : x₀.2 + (splitPairK c).2 + δ.2 + x₀.2 = (splitPairK c).2 + δ.2 := by
          calc x₀.2 + (splitPairK c).2 + δ.2 + x₀.2 = (splitPairK c).2 + δ.2 + (x₀.2 + x₀.2) := by ring
            _ = (splitPairK c).2 + δ.2 := by rw [add_self_polyK, add_zero]
        rw [heq]; exact add_mem hsc_mem.2 hδ0.2
      · dsimp only [g]
        rw [frobNormMapK_add, frobNormMapK_add, frobNormMapK_splitPairK]
        have hsum : frobNormMapK x₀ + c + frobNormMapK δ + r =
            (frobNormMapK x₀ + r + c) + frobNormMapK δ := by ring
        rw [hsum]; exact dvd_add hc_dvd hδP
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => add_left_cancel hab)]
  exact card_frobNormSubspaceK hbal hPm hPd

/-- One-step multiplicative finite difference `(Δ_δ f)(x) = f(x) · f(x + δ)`. -/
def deltaOne {G : Type*} [Add G] (δ : G) (f : G → ℤ) (x : G) : ℤ :=
  f x * f (x + δ)

/-- Iterated multiplicative finite difference along a list of shifts `ds`. -/
def deltaList {G : Type*} [Add G] : List G → (G → ℤ) → (G → ℤ)
  | [], f => f
  | δ :: ds, f => deltaList ds (deltaOne δ f)

@[simp] theorem deltaList_nil {G : Type*} [Add G] (f : G → ℤ) : deltaList [] f = f := rfl

@[simp] theorem deltaList_cons {G : Type*} [Add G] (δ : G) (ds : List G) (f : G → ℤ) :
    deltaList (δ :: ds) f = deltaList ds (deltaOne δ f) := rfl

theorem deltaList_append {G : Type*} [Add G] (ds₁ ds₂ : List G) (f : G → ℤ) :
    deltaList (ds₁ ++ ds₂) f = deltaList ds₂ (deltaList ds₁ f) := by
  induction ds₁ generalizing f with
  | nil => rfl
  | cons δ ds ih => simp only [List.cons_append, deltaList_cons, ih]

theorem deltaOne_mul {G : Type*} [Add G] (δ : G) (f g : G → ℤ) (x : G) :
    deltaOne δ (fun y => f y * g y) x = deltaOne δ f x * deltaOne δ g x := by
  unfold deltaOne; ring

theorem deltaList_mul {G : Type*} [Add G] (ds : List G) (f g : G → ℤ) (x : G) :
    deltaList ds (fun y => f y * g y) x = deltaList ds f x * deltaList ds g x := by
  induction ds generalizing f g with
  | nil => rfl
  | cons δ ds ih =>
    simp only [deltaList_cons]
    have hfun : deltaOne δ (fun y => f y * g y) = fun y => deltaOne δ f y * deltaOne δ g y :=
      funext (deltaOne_mul δ f g)
    rw [hfun, ih]

theorem deltaList_finset_prod {G ι : Type*} [Add G] (ds : List G) (s : Finset ι)
    (f : ι → G → ℤ) (x : G) :
    deltaList ds (fun y => ∏ i ∈ s, f i y) x = ∏ i ∈ s, deltaList ds (f i) x := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ∀ l : List G, deltaList l (fun _ => (1 : ℤ)) x = 1 := fun l => by
      induction l generalizing x with
      | nil => rfl
      | cons δ l ih =>
        have : deltaOne δ (fun _ => (1 : ℤ)) = fun _ => 1 := funext (fun _ => by simp [deltaOne])
        rw [deltaList_cons, this, ih]
    simpa using h1 ds
  | insert a s ha ih => simp_rw [Finset.prod_insert ha]; rw [deltaList_mul, ih]

theorem deltaOne_comm {G : Type*} [AddCommSemigroup G] (δ₁ δ₂ : G) (f : G → ℤ) :
    deltaOne δ₁ (deltaOne δ₂ f) = deltaOne δ₂ (deltaOne δ₁ f) := by
  ext x; unfold deltaOne
  have h : x + δ₁ + δ₂ = x + δ₂ + δ₁ := by rw [add_assoc, add_comm δ₁ δ₂, ← add_assoc]
  rw [h]; ring

theorem deltaList_comm_head {G : Type*} [AddCommSemigroup G] (δ : G) (ds : List G) (f : G → ℤ) :
    deltaList (ds ++ [δ]) f = deltaList (δ :: ds) f := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, deltaList_cons]
    rw [ih (deltaOne d f), deltaList_cons, deltaOne_comm d δ f]

theorem deltaList_perm {G : Type*} [AddCommMonoid G] {ds₁ ds₂ : List G}
    (hperm : ds₁.Perm ds₂) (f : G → ℤ) : deltaList ds₁ f = deltaList ds₂ f := by
  induction hperm generalizing f with
  | nil => rfl
  | cons x _ ih => simp only [deltaList_cons]; exact ih (deltaOne x f)
  | swap x y l => simp only [deltaList_cons]; rw [deltaOne_comm x y f]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem deltaList_abs_le_one {G : Type*} [Add G] (ds : List G) {f : G → ℤ}
    (hf : ∀ x, |f x| ≤ 1) (x : G) : |deltaList ds f x| ≤ 1 := by
  induction ds generalizing f with
  | nil => exact hf x
  | cons δ ds ih =>
    rw [deltaList_cons]
    refine ih (fun y => ?_)
    unfold deltaOne; rw [abs_mul]
    calc |f y| * |f (y + δ)| ≤ 1 * 1 := mul_le_mul (hf y) (hf _) (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

/-- Boolean-cube shift combination `∑ i, if ε i then ds[i] else 0`. -/
def bitShiftSum {G : Type*} [AddCommMonoid G] (ds : List G) (ε : Fin ds.length → Bool) : G :=
  ∑ i : Fin ds.length, if ε i then ds[i] else 0

theorem deltaList_eq_prod_bits {G : Type*} [AddCommMonoid G] (ds : List G) (f : G → ℤ) (x : G) :
    deltaList ds f x = ∏ ε : Fin ds.length → Bool, f (x + bitShiftSum ds ε) := by
  induction ds generalizing f x with
  | nil =>
    simp only [deltaList_nil, List.length_nil, bitShiftSum, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ε; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.prod_singleton]
  | cons δ ds ih =>
    rw [deltaList_cons, ih (deltaOne δ f) x]
    unfold deltaOne; rw [Finset.prod_mul_distrib]
    let e : (Bool × (Fin ds.length → Bool)) ≃ (Fin (δ :: ds).length → Bool) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun ε => (ε 0, fun j => ε j.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun _ => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
    rw [← Fintype.prod_equiv e (fun p => f (x + bitShiftSum (δ :: ds) (e p)))
      (fun ε => f (x + bitShiftSum (δ :: ds) ε)) (fun _ => rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    have hfalse : ∀ g : Fin ds.length → Bool,
        bitShiftSum (δ :: ds) (e (false, g)) = bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (false, g) i then (δ :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    have htrue : ∀ g : Fin ds.length → Bool,
        bitShiftSum (δ :: ds) (e (true, g)) = δ + bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (true, g) i then (δ :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    simp_rw [hfalse, htrue]
    rw [mul_comm]; congr 1
    refine Finset.prod_congr rfl (fun g _ => ?_)
    rw [add_assoc, add_comm δ, ← add_assoc]

/-- Characteristic-2 cubic 3-difference annihilation (`3! = 6 ≡ 0 mod 2`). -/
theorem cube_three_diff_eq_zero {E : Type*} [CommRing E] [CharP E 2] (y s₁ s₂ s₃ : E) :
    (∑ ε : Fin 3 → Bool,
      (y + (if ε 0 then s₁ else 0) + (if ε 1 then s₂ else 0) + (if ε 2 then s₃ else 0)) ^ 3) = 0 := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun ε => (ε 0, ε 1, ε 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => funext fun i => by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p => (y + (if p.1 then s₁ else 0) +
      (if p.2.1 then s₂ else 0) + (if p.2.2 then s₃ else 0)) ^ 3)
      (fun ε => (y + (if ε 0 then s₁ else 0) + (if ε 1 then s₂ else 0) + (if ε 2 then s₃ else 0)) ^ 3)
      (fun ⟨_, _, _⟩ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hexp :
      ((y + s₁ + s₂ + s₃) ^ 3 + (y + s₁ + s₂) ^ 3 + ((y + s₁ + s₃) ^ 3 + (y + s₁) ^ 3) +
        ((y + s₂ + s₃) ^ 3 + (y + s₂) ^ 3 + ((y + s₃) ^ 3 + y ^ 3))) =
      2 * (4 * y ^ 3 + 6 * y ^ 2 * s₁ + 6 * y ^ 2 * s₂ + 6 * y ^ 2 * s₃ +
        6 * y * s₁ ^ 2 + 6 * y * s₂ ^ 2 + 6 * y * s₃ ^ 2 +
        6 * y * s₁ * s₂ + 6 * y * s₁ * s₃ + 6 * y * s₂ * s₃ +
        2 * s₁ ^ 3 + 2 * s₂ ^ 3 + 2 * s₃ ^ 3 +
        3 * s₁ ^ 2 * s₂ + 3 * s₁ ^ 2 * s₃ + 3 * s₁ * s₂ ^ 2 + 3 * s₁ * s₃ ^ 2 +
        3 * s₂ ^ 2 * s₃ + 3 * s₂ * s₃ ^ 2 + 3 * s₁ * s₂ * s₃) := by ring
  rw [hexp, h2, zero_mul]

/-- Local pole coordinate `u = a + σ² b ∈ AdjoinRoot P`. -/
noncomputable def poleCoordK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (x : K[X] × K[X]) : AdjoinRoot P :=
  AdjoinRoot.mk P x.1 + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P x.2

/-- Local pole set `S_P(U) = {η_u : u ∈ U} ⊆ AdjoinRoot P`. -/
noncomputable def poleSetK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (U : Finset K[X]) : Finset (AdjoinRoot P) :=
  U.image (fun u => etaLocalK P u)

omit [Fintype K] [CharP K 2] in
theorem poleCoordK_add (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (x δ : K[X] × K[X]) :
    poleCoordK P (x + δ) = poleCoordK P x + poleCoordK P δ := by
  unfold poleCoordK; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring

omit [Fintype K] [CharP K 2] in
theorem poleCoordK_sq (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (x : K[X] × K[X]) :
    (poleCoordK P x) ^ 2 = AdjoinRoot.mk P (frobNormMapK x) := by
  unfold poleCoordK frobNormMapK
  rw [CharTwo.add_sq, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, sigmaRootK_pow_four]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X]

omit [Fintype K] [CharP K 2] in
theorem poleCoordK_eq_zero_iff (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (x : K[X] × K[X]) :
    poleCoordK P x = 0 ↔ P ∣ frobNormMapK x := by
  rw [← AdjoinRoot.mk_eq_zero, ← poleCoordK_sq P x, sq_eq_zero_iff]

theorem poleCoordK_mem_poleSetK_iff (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (U : Finset K[X]) (x : K[X] × K[X]) :
    poleCoordK P x ∈ poleSetK P U ↔ ∃ u ∈ U, P ∣ frobNormMapK x + u := by
  unfold poleSetK; rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨u, hu, ?_⟩
    have h0 : poleCoordK P (x + splitPairK u) = 0 := by
      rw [poleCoordK_add, ← heq]; exact CharTwo.add_self_eq_zero _
    have hd := (poleCoordK_eq_zero_iff P _).mp h0
    rwa [frobNormMapK_add, frobNormMapK_splitPairK] at hd
  · rintro ⟨u, hu, hdvd⟩
    refine ⟨u, hu, ?_⟩
    have h0 : poleCoordK P (x + splitPairK u) = 0 :=
      (poleCoordK_eq_zero_iff P _).mpr (by rwa [frobNormMapK_add, frobNormMapK_splitPairK])
    rw [poleCoordK_add] at h0
    exact ((add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp h0).symm

theorem abs_signZ2_K (x : ZMod 2) : |Char2Chowla.Part1.signZ2 x| = 1 := by
  unfold Char2Chowla.Part1.signZ2; split_ifs <;> decide

theorem prod_signZ2_K {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, Char2Chowla.Part1.signZ2 (f i)) = Char2Chowla.Part1.signZ2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Char2Chowla.Part1.signZ2_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Char2Chowla.Part1.signZ2_add]

/-- Multi-shift local Double-Frobenius factor `χ_{P, M}^{(U)}(x)` (typeclass-explicit). -/
noncomputable def chiMultiPKaux (P M : K[X]) (U : Finset K[X])
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : K[X] × K[X]) : ℤ :=
  if poleCoordK P x ∈ poleSetK P U then 0
  else Char2Chowla.Part1.signZ2 (∑ u ∈ U, localPhiSimpleK P M (x.1 + split0K u) (x.2 + split1K u))

/-- Plain multi-shift local Double-Frobenius factor `χ_{P, M}^{(U)}(x)`. -/
noncomputable def chiMultiPK (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) : ℤ :=
  if hIrr : Irreducible P then
    letI : Fact (Irreducible P) := ⟨hIrr⟩
    letI : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    letI : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    chiMultiPKaux P M U x
  else 0

omit [Fintype K] [CharP K 2] in
theorem mk_modByMonic_K {P : K[X]} (_hPm : P.Monic) (A : K[X]) :
    AdjoinRoot.mk P (A %ₘ P) = AdjoinRoot.mk P A := by
  have h := Polynomial.modByMonic_add_div A P
  have hmk := congrArg (AdjoinRoot.mk P) h
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
  exact hmk

theorem chiMultiPKaux_modByMonic (P M : K[X]) (U : Finset K[X]) (hPm : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : K[X] × K[X]) :
    chiMultiPKaux P M U x = chiMultiPKaux P M U (x.1 %ₘ P, x.2 %ₘ P) := by
  unfold chiMultiPKaux poleCoordK localPhiSimpleK
  simp only [map_add, mk_modByMonic_K hPm]

theorem chiMultiPK_modByMonic (M : K[X]) (U : Finset K[X]) {P : K[X]} (hPm : P.Monic)
    (x : K[X] × K[X]) :
    chiMultiPK M U P x = chiMultiPK M U P (x.1 %ₘ P, x.2 %ₘ P) := by
  unfold chiMultiPK
  split_ifs with hIrr
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    exact chiMultiPKaux_modByMonic P M U hPm x
  · rfl

theorem abs_chiMultiPKaux_le_one (P M : K[X]) (U : Finset K[X])
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : K[X] × K[X]) : |chiMultiPKaux P M U x| ≤ 1 := by
  unfold chiMultiPKaux; split_ifs
  · simp
  · rw [abs_signZ2_K]

theorem abs_chiMultiPK_le_one (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) :
    |chiMultiPK M U P x| ≤ 1 := by
  unfold chiMultiPK; split_ifs with hIrr
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    exact abs_chiMultiPKaux_le_one P M U x
  · simp

/-- **3-Step Cubic Annihilation (local form over `K[X]`)**:
For `δ₁, δ₂, δ₃` with `P ∣ frobNormMapK δ_j`, the 3-step finite difference of `chiMultiPKaux`
annihilates the Artin–Schreier cubic phase identically via `3! = 6 ≡ 0 mod 2` and `𝔽₂`-linearity of `trEF2 P`. -/
theorem lem_3step_cubic_annihilation_local_Fq {P M : K[X]} {U : Finset K[X]}
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : P ∣ frobNormMapK δ₁) (h2 : P ∣ frobNormMapK δ₂) (h3 : P ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiPKaux P M U) x =
      if poleCoordK P x ∉ poleSetK P U then 1 else 0 := by
  rw [deltaList_eq_prod_bits]
  have hp1 : poleCoordK P δ₁ = 0 := (poleCoordK_eq_zero_iff P δ₁).mpr h1
  have hp2 : poleCoordK P δ₂ = 0 := (poleCoordK_eq_zero_iff P δ₂).mpr h2
  have hp3 : poleCoordK P δ₃ = 0 := (poleCoordK_eq_zero_iff P δ₃).mpr h3
  have hshift_eq : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
      bitShiftSum [δ₁, δ₂, δ₃] ε =
        (if ε 0 then δ₁ else 0) + (if ε 1 then δ₂ else 0) + (if ε 2 then δ₃ else 0) := fun ε => by
    unfold bitShiftSum
    change (∑ i : Fin 3, if ε i then [δ₁, δ₂, δ₃][i] else 0) = _
    rw [Fin.sum_univ_three]; rfl
  have hpc_inv : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
      poleCoordK P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) = poleCoordK P x := fun ε => by
    rw [hshift_eq ε, poleCoordK_add, poleCoordK_add, poleCoordK_add]
    have h0 : poleCoordK P 0 = 0 := by simp [poleCoordK]
    have c1 : poleCoordK P (if ε 0 then δ₁ else 0) = 0 := by split_ifs <;> assumption
    have c2 : poleCoordK P (if ε 1 then δ₂ else 0) = 0 := by split_ifs <;> assumption
    have c3 : poleCoordK P (if ε 2 then δ₃ else 0) = 0 := by split_ifs <;> assumption
    rw [c1, c2, c3, add_zero, add_zero, add_zero]
  by_cases hmem : poleCoordK P x ∈ poleSetK P U
  · rw [ite_eq_right (not_not.mpr hmem)]
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
    unfold chiMultiPKaux; rw [hpc_inv, ite_eq_left hmem]
  · rw [ite_eq_left hmem]
    have hfac : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        chiMultiPKaux P M U (x + bitShiftSum [δ₁, δ₂, δ₃] ε) =
          Char2Chowla.Part1.signZ2 (∑ u ∈ U, localPhiSimpleK P M
            ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + split0K u)
            ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + split1K u)) := fun ε => by
      unfold chiMultiPKaux; rw [hpc_inv, ite_eq_right hmem]
    simp_rw [hfac]
    rw [prod_signZ2_K, Finset.sum_comm]
    suffices hzero : ∀ u ∈ U,
        (∑ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
          localPhiSimpleK P M ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + split0K u)
            ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + split1K u)) = 0 by
      rw [Finset.sum_eq_zero hzero, Char2Chowla.Part1.signZ2_zero]
    intro u _
    unfold localPhiSimpleK
    rw [← map_sum (trEF2 P)]
    set denom : AdjoinRoot P := (dLocalK P M) ^ 2 * (poleCoordK P x + etaLocalK P u)
    have hden : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        (dLocalK P M) ^ 2 *
          (AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + split0K u) +
            (sigmaRootK P) ^ 2 *
              AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + split1K u)) = denom := fun ε => by
      congr 1
      have h1' : AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).1 + split0K u) +
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + split1K u) =
          poleCoordK P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) + etaLocalK P u := by
        unfold poleCoordK etaLocalK; simp only [map_add]; ring
      rw [h1', hpc_inv]
    simp_rw [hden, div_eq_mul_inv, ← Finset.sum_mul]
    set y : AdjoinRoot P := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u) +
      sigmaRootK P * dLocalK P M
    have hnum : ∀ ε : Fin 3 → Bool,
        (AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + split1K u) +
          sigmaRootK P * dLocalK P M) ^ 3 =
        (y + (if ε 0 then AdjoinRoot.mk P δ₁.2 else 0) +
          (if ε 1 then AdjoinRoot.mk P δ₂.2 else 0) +
          (if ε 2 then AdjoinRoot.mk P δ₃.2 else 0)) ^ 3 := fun ε => by
      rw [hshift_eq ε]
      have hif : ∀ (b : Bool) (d : K[X] × K[X]),
          AdjoinRoot.mk P (if b then d else (0 : K[X] × K[X])).2 =
            if b then AdjoinRoot.mk P d.2 else 0 := fun b d => by cases b <;> simp
      simp only [Prod.snd_add, map_add, hif]; congr 1; dsimp only [y]; ring
    have hsum0 : (∑ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        (AdjoinRoot.mk P ((x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 + split1K u) +
          sigmaRootK P * dLocalK P M) ^ 3) = 0 := by
      change (∑ ε : Fin 3 → Bool, _) = 0
      simp_rw [hnum]
      exact cube_three_diff_eq_zero y _ _ _
    rw [hsum0, zero_mul, map_zero]

theorem lem_3step_cubic_annihilation_local_plain_Fq {P M : K[X]} {U : Finset K[X]}
    (hIrr : Irreducible P) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : P ∣ frobNormMapK δ₁) (h2 : P ∣ frobNormMapK δ₂) (h3 : P ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiPK M U P) x =
      if ∀ u ∈ U, ¬ (P ∣ frobNormMapK x + u) then 1 else 0 := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  have hfn : chiMultiPK M U P = chiMultiPKaux P M U := by
    ext y; unfold chiMultiPK; rw [dite_eq_left hIrr]
  rw [hfn, lem_3step_cubic_annihilation_local_Fq h1 h2 h3 x]
  have hiff : poleCoordK P x ∉ poleSetK P U ↔ ∀ u ∈ U, ¬ (P ∣ frobNormMapK x + u) := by
    rw [poleCoordK_mem_poleSetK_iff]; push Not; rfl
  simp only [hiff]

/-- Product of multi-shift local factors across all irreducible divisors of `B`. -/
noncomputable def chiProdK (compM : K[X] → K[X]) (compU : K[X] → Finset K[X]) (B : K[X])
    (x : K[X] × K[X]) : ℤ :=
  ∏ P ∈ irredSuppK B, chiMultiPK (compM P) (compU P) P x

private theorem lem_3step_pointwise_bound_Fq
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (ds_other : List (K[X] × K[X]))
    {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (hd1 : B ∣ frobNormMapK δ₁) (hd2 : B ∣ frobNormMapK δ₂) (hd3 : B ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProdK compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0 := by
  have hcomm_list : ∀ f : (K[X] × K[X]) → ℤ,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) f = deltaList ds_other (deltaList [δ₁, δ₂, δ₃] f) := by
    intro f; rw [deltaList_append]
    have hstep : ∀ (δ : K[X] × K[X]) (g : _ → ℤ),
        deltaOne δ (deltaList ds_other g) = deltaList ds_other (deltaOne δ g) := fun δ g => by
      have h1' := deltaList_comm_head δ ds_other g
      rw [deltaList_append, deltaList_cons] at h1'; simpa [deltaList] using h1'
    simp only [deltaList_cons, deltaList_nil]; rw [hstep δ₁, hstep δ₂, hstep δ₃]
  have hP_ind : ∀ P ∈ irredSuppK B, ∀ y,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiMultiPK (compM P) (compU P) P) y =
        if ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
            ¬ (P ∣ frobNormMapK (y + bitShiftSum ds_other ε) + u) then 1 else 0 := by
    intro P hP y
    have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
    have hPr : Prime P := prime_of_mem_irredSuppK hP
    have hPB : P ∣ B := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
    rw [hcomm_list, deltaList_eq_prod_bits]
    have h3s : ∀ z, deltaList [δ₁, δ₂, δ₃] (chiMultiPK (compM P) (compU P) P) z =
        if ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK z + u) then 1 else 0 := fun z =>
      lem_3step_cubic_annihilation_local_plain_Fq hIrr (dvd_trans hPB hd1) (dvd_trans hPB hd2)
        (dvd_trans hPB hd3) z
    simp_rw [h3s]
    by_cases hall : ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
        ¬ (P ∣ frobNormMapK (y + bitShiftSum ds_other ε) + u)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun ε _ => ite_eq_left (hall ε))
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
      rw [ite_eq_right]; push Not; exact ⟨u, hu, hd⟩
  unfold chiProdK; rw [deltaList_finset_prod]
  have hprod_eq : (∏ P ∈ irredSuppK B,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiMultiPK (compM P) (compU P) P) x) =
      if ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
          ¬ (P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u) then 1 else 0 := by
    by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
        ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u)
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun P hP => by rw [hP_ind P hP x, ite_eq_left (hall P hP)])
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero hP ?_
      rw [hP_ind P hP x, ite_eq_right]; push Not; exact ⟨ε, u, hu, hd⟩
  rw [hprod_eq]
  by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
      ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u)
  · rw [ite_eq_left hall, Int.cast_one, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  · rw [ite_eq_right hall, Int.cast_zero, sub_zero, abs_one]
    push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
    have hnonneg : ∀ Q ∈ irredSuppK B, (0 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool,
        ∑ v ∈ compU Q, if Q ∣ frobNormMapK (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0 :=
      fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    have h1' : (1 : ℝ) ≤ ∑ v ∈ compU P,
        if P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + v then (1 : ℝ) else 0 := by
      have hle := Finset.single_le_sum
        (f := fun v => if P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + v then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
      simpa [hd] using hle
    have h2' : (1 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool, ∑ v ∈ compU P,
        if P ∣ frobNormMapK (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0 :=
      h1'.trans (Finset.single_le_sum
        (f := fun e => ∑ v ∈ compU P,
          if P ∣ frobNormMapK (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ ε))
    exact h2'.trans (Finset.single_le_sum hnonneg hP)

/-- **Global `L¹` pole-avoidance bound over `K[X]`**:
`(1 / q^{α+β}) ∑_{x ∈ subBoxK} |1 - Δ_{ds_other ++ [δ₁,δ₂,δ₃]} chiProdK B x| ≤ 2^{|ds_other|} L ∑_{P ∣ B} q^{-deg P}`. -/
theorem lem_3step_cubic_annihilation_l1_Fq {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β)
    (hU : ∀ P ∈ irredSuppK B, (compU P).card ≤ L)
    (ds_other : List (K[X] × K[X])) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : δ₁ ∈ frobNormSubspaceK α β B) (h2 : δ₂ ∈ frobNormSubspaceK α β B)
    (h3 : δ₃ ∈ frobNormSubspaceK α β B) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProdK compM compU B) x : ℝ)| ≤
        (2 : ℝ) ^ ds_other.length * (L : ℝ) *
          ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hd1 : B ∣ frobNormMapK δ₁ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h1).2
  have hd2 : B ∣ frobNormMapK δ₂ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h2).2
  have hd3 : B ∣ frobNormMapK δ₃ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h3).2
  have hpt := fun x => lem_3step_pointwise_bound_Fq compM compU hBm ds_other hd1 hd2 hd3 x
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hsum_le : (∑ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProdK compM compU B) x : ℝ)|) ≤
      ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
    calc _ ≤ ∑ x ∈ subBoxK α β x₀, ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool,
            ∑ u ∈ compU P, if P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
            ∑ x ∈ subBoxK α β x₀, if P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ε _ => Finset.sum_comm)
      _ ≤ ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
          refine Finset.sum_le_sum (fun P hP => ?_)
          have hPr : Prime P := prime_of_mem_irredSuppK hP
          have hPm : P.Monic := monic_of_mem_irredSuppK hP
          have hPB : P ∣ B := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
          have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
          have hinner : ∀ (ε : Fin ds_other.length → Bool) (u : K[X]),
              (∑ x ∈ subBoxK α β x₀, if P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0) =
              (qK K : ℝ) ^ (α + β - P.natDegree) := fun ε u => by
            have hrew : ∀ x, (P ∣ frobNormMapK (x + bitShiftSum ds_other ε) + u) ↔
                (P ∣ frobNormMapK x + (frobNormMapK (bitShiftSum ds_other ε) + u)) := fun x => by
              rw [frobNormMapK_add, add_assoc]
            simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_one]
            exact_mod_cast card_subBoxK_filter_dvd hbal x₀ hPm hPd _
          simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool]
          push_cast
          have hUL : ((compU P).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hU P hP
          calc (2 : ℝ) ^ ds_other.length * (((compU P).card : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree))
              ≤ (2 : ℝ) ^ ds_other.length * ((L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUL (by positivity)) (by positivity)
            _ = _ := by ring
  calc (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProdK compM compU B) x : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ ds_other.length * (L : ℝ) *
        ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun P hP => ?_)
        have hPr : Prime P := prime_of_mem_irredSuppK hP
        have hPB : P ∣ B := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
        have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
        have hpow : (qK K : ℝ) ^ (α + β - P.natDegree) / (qK K : ℝ) ^ (α + β) =
            (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
          rw [_root_.zpow_neg, zpow_natCast]
          have hadd : (qK K : ℝ) ^ (α + β) = (qK K : ℝ) ^ (α + β - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
            rw [← pow_add, Nat.sub_add_cancel hPd]
          rw [hadd]; field_simp [hqpos.ne']
        rw [← hpow]; ring

theorem abs_one_sub_finset_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) :
    |1 - ∏ i ∈ s, a i| ≤ ∑ i ∈ s, |1 - a i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hai : |a i| ≤ 1 := ha i (Finset.mem_insert_self i s)
    have hsplit : (1 : ℝ) - a i * ∏ j ∈ s, a j = (1 - a i) + a i * (1 - ∏ j ∈ s, a j) := by ring
    have hih := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    calc |1 - a i * ∏ j ∈ s, a j| = |(1 - a i) + a i * (1 - ∏ j ∈ s, a j)| := by rw [hsplit]
      _ ≤ |1 - a i| + |a i * (1 - ∏ j ∈ s, a j)| := abs_add_le _ _
      _ = |1 - a i| + |a i| * |1 - ∏ j ∈ s, a j| := by rw [abs_mul]
      _ ≤ |1 - a i| + 1 * |1 - ∏ j ∈ s, a j| :=
            add_le_add_right (mul_le_mul_of_nonneg_right hai (abs_nonneg _)) _
      _ ≤ |1 - a i| + ∑ j ∈ s, |1 - a j| := by rw [one_mul]; exact add_le_add_right hih _

/-- Multi-bin `L¹` vaporization bound over `K[X]`. -/
theorem lem_3step_cubic_annihilation_l1_multi_Fq {α β L t : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : Fin t → K[X]) (hBm : ∀ r, (B r).Monic) (hBd : ∀ r, (B r).natDegree ≤ α + β)
    (hU : ∀ r, ∀ P ∈ irredSuppK (B r), (compU P).card ≤ L)
    (ds : List (K[X] × K[X]))
    (h3 : ∀ r : Fin t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
      ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
      δ₁ ∈ frobNormSubspaceK α β (B r) ∧
      δ₂ ∈ frobNormSubspaceK α β (B r) ∧
      δ₃ ∈ frobNormSubspaceK α β (B r)) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - ∏ r : Fin t, (deltaList ds (chiProdK compM compU (B r)) x : ℝ)| ≤
        (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have habs : ∀ r : Fin t, ∀ x, |(deltaList ds (chiProdK compM compU (B r)) x : ℝ)| ≤ 1 := by
    intro r x
    have h1 : ∀ y, |chiProdK compM compU (B r) y| ≤ 1 := fun y => by
      unfold chiProdK; rw [Finset.abs_prod]
      calc ∏ P ∈ irredSuppK (B r), |chiMultiPK (compM P) (compU P) P y|
          ≤ ∏ _P ∈ irredSuppK (B r), (1 : ℤ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)
        _ = 1 := by simp
    exact_mod_cast deltaList_abs_le_one ds h1 x
  calc (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          |(1 : ℝ) - ∏ r : Fin t, (deltaList ds (chiProdK compM compU (B r)) x : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          ∑ r : Fin t, |(1 : ℝ) - (deltaList ds (chiProdK compM compU (B r)) x : ℝ)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
        exact abs_one_sub_finset_prod_le Finset.univ _ (fun r _ => habs r x)
    _ = ∑ r : Fin t, (1 / (qK K : ℝ) ^ (α + β)) *
          ∑ x ∈ subBoxK α β x₀, |(1 : ℝ) - (deltaList ds (chiProdK compM compU (B r)) x : ℝ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ r : Fin t, (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        obtain ⟨ds_other, δ₁, δ₂, δ₃, hperm, h1, h2, h3'⟩ := h3 r
        have hlen : ds_other.length = ds.length - 3 := by
          have := hperm.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
        have hdl : ∀ x, deltaList ds (chiProdK compM compU (B r)) x =
            deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProdK compM compU (B r)) x := fun x =>
          congrFun (deltaList_perm hperm _) x
        simp_rw [hdl]; rw [← hlen]
        exact lem_3step_cubic_annihilation_l1_Fq hbal x₀ compM compU (hBm r) (hBd r) (hU r)
          ds_other h1 h2 h3'
    _ = (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum]

end CubicAnnihilation

end Char2Chowla.Part27a3A
