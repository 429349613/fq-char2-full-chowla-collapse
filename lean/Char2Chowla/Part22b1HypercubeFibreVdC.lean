/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part19b1FibreVdCProp3
import Char2Chowla.Part20a2OddFibreVdC
import Char2Chowla.Part22a3ShiftedHypercubeWd

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 22b1: Hypercube Fibre van der Corput (`prop:vdc-hyper`), `lem:gamma-d`, & General Divisor Moment

This module formalizes **Proposition `prop:vdc-hyper`** (both `(i)` even degree `n = 2m` and
`(ii)` odd degree `n = 2m + 1`), **Lemma `lem:gamma-d`**, and the general-`K` divisor-moment
bound over `(ZMod 2)[X]`:

* `hyperA d = 2^(d + 3)`, `hyperC d = 2^(d + 2) * (1 + 2^d)`, `hyperK d = 2^(d + 1) + 1`,
  `hyperGamma d = 2^(d + 2) + 4`.
* **`lem_gamma_d`**: `2^(d + 1) + 1/2 < √(C_d) < 2^(d + 1) + 1` and
  `⌈2 (√(C_d) + 1)⌉ = 2^(d + 2) + 4` for all `d ≥ 1`.
* **`sum_pow_omega_monicDeg`**: `∑_{F ∈ M_r} K^{ω(F)} ≤ 2^r · choose (r + K - 1) r` for all `K ≥ 1`.
* **Unconditional `Π_d ≤ 2^{ω_b}`**: every good prime `P ∤ B_V` satisfies `2^d ≤ q_P`
  (`good_prime_deg_ge_d`), forcing `1 + 2^d / q_P ≤ 2` with zero small-prime restriction.
* **`prop_vdc_hyper_even_sq` / `prop_vdc_hyper_even`**: even-degree hypercube fibre VdC bound.
* **`prop_vdc_hyper_odd_sq` / `prop_vdc_hyper_odd`**: odd-degree hypercube fibre VdC bound.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part22b1

open Polynomial Finset
open Char2Chowla.Part22a1
open Char2Chowla.Part22a3

/-! ## §1. Constants `A_d`, `C_d`, `K_d`, `γ_d`, Lemma `lem:gamma-d`, and Divisor Moment -/

section ConstantsAndDivisorMoment

/-- First hypercube VdC base `A_d = 2^{d+3}`. -/
def hyperA (d : ℕ) : ℕ := 2 ^ (d + 3)
/-- Second hypercube VdC base `C_d = 2^{d+2} (1 + 2^d)`. -/
def hyperC (d : ℕ) : ℕ := 2 ^ (d + 2) * (1 + 2 ^ d)
/-- Integer ceiling of `√C_d`: `K_d = 2^{d+1} + 1`. -/
def hyperK (d : ℕ) : ℕ := 2 ^ (d + 1) + 1
/-- Exact cutoff constant `γ_d = 2^{d+2} + 4`. -/
def hyperGamma (d : ℕ) : ℕ := 2 ^ (d + 2) + 4

theorem hyperA_lt_hyperC {d : ℕ} (hd : 1 ≤ d) : hyperA d < hyperC d := by
  unfold hyperA hyperC
  have h2 : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have hp : 2 ^ (d + 3) = 2 ^ (d + 2) * 2 := by rw [pow_succ]
  rw [hp]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))

theorem hyperC_lt_hyperK_sq (d : ℕ) : hyperC d < (hyperK d) ^ 2 := by
  unfold hyperC hyperK
  have h1 : (2 ^ (d + 1) + 1) ^ 2 = 2 ^ (d + 2) * (1 + 2 ^ d) + 1 := by
    have ha : 2 ^ (d + 1) * 2 ^ (d + 1) = 2 ^ (d + 2) * 2 ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hb : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by rw [← pow_succ']
    linarith [show (2 ^ (d + 1) + 1) ^ 2 = 2 ^ (d + 1) * 2 ^ (d + 1) + 2 * 2 ^ (d + 1) + 1 by ring,
      show 2 ^ (d + 2) * (1 + 2 ^ d) = 2 ^ (d + 2) + 2 ^ (d + 2) * 2 ^ d by ring]
  omega

/-- **Lemma `lem:gamma-d`**: for every `d ≥ 1`,
`2^{d+1} + 1/2 < √C_d < 2^{d+1} + 1` and `⌈2 (√C_d + 1)⌉ = 2^{d+2} + 4`. -/
theorem lem_gamma_d {d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ (d + 1) + 1 / 2 < Real.sqrt (hyperC d : ℝ) ∧
    Real.sqrt (hyperC d : ℝ) < (2 : ℝ) ^ (d + 1) + 1 ∧
    Nat.ceil (2 * (Real.sqrt (hyperC d : ℝ) + 1)) = hyperGamma d := by
  have hC_pos : (0 : ℝ) < (hyperC d : ℝ) := by unfold hyperC; positivity
  have hsq : Real.sqrt (hyperC d : ℝ) ^ 2 = (hyperC d : ℝ) := Real.sq_sqrt hC_pos.le
  have hsqrt_nn : 0 ≤ Real.sqrt (hyperC d : ℝ) := Real.sqrt_nonneg _
  have hC_eq : (hyperC d : ℝ) = ((2 : ℝ) ^ (d + 1)) ^ 2 + 2 * (2 : ℝ) ^ (d + 1) := by
    unfold hyperC; push_cast
    rw [show (2 : ℝ) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) by rw [pow_succ'],
      show (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d by rw [pow_succ']]; ring
  have h2d : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ d + 1 by omega)
  have hlo : (2 : ℝ) ^ (d + 1) + 1 / 2 < Real.sqrt (hyperC d : ℝ) := by nlinarith [hsq, hC_eq, h2d, hsqrt_nn]
  have hhi : Real.sqrt (hyperC d : ℝ) < (2 : ℝ) ^ (d + 1) + 1 := by nlinarith [hsq, hC_eq, hsqrt_nn]
  have hceil : Nat.ceil (2 * (Real.sqrt (hyperC d : ℝ) + 1)) = hyperGamma d := by
    rw [Nat.ceil_eq_iff (by unfold hyperGamma; positivity)]
    have hg : (hyperGamma d : ℝ) = 2 * (2 : ℝ) ^ (d + 1) + 4 := by
      unfold hyperGamma; push_cast; rw [pow_succ']
    have hgm : ((hyperGamma d - 1 : ℕ) : ℝ) = (hyperGamma d : ℝ) - 1 := by
      rw [Nat.cast_sub (by unfold hyperGamma; exact Nat.le_add_left 1 _), Nat.cast_one]
    rw [hgm, hg]; constructor <;> linarith
  exact ⟨hlo, hhi, hceil⟩

theorem hyperC_rpow_half_le_hyperK (d k : ℕ) :
    (hyperC d : ℝ) ^ ((k : ℝ) / 2) ≤ (hyperK d : ℝ) ^ k := by
  have hC_nn : (0 : ℝ) ≤ (hyperC d : ℝ) := Nat.cast_nonneg _
  have hsq : (hyperC d : ℝ) ≤ ((hyperK d : ℝ)) ^ 2 := by
    exact_mod_cast (hyperC_lt_hyperK_sq d).le
  rw [show (k : ℝ) / 2 = (1 / 2 : ℝ) * (k : ℝ) by ring, Real.rpow_mul hC_nn, Real.rpow_natCast]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have hsqrt : ((hyperC d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (hyperC d : ℝ) := by
    rw [← Real.rpow_natCast ((hyperC d : ℝ) ^ _), ← Real.rpow_mul hC_nn]; norm_num
  nlinarith [show (0 : ℝ) ≤ (hyperC d : ℝ) ^ (1 / 2 : ℝ) by positivity,
    show (0 : ℝ) ≤ (hyperK d : ℝ) by positivity]

/-- General binomial upper bound: `choose (r + k) r ≤ (r + k)^k`. -/
theorem choose_add_le_pow (r k : ℕ) : (Nat.choose (r + k) r : ℝ) ≤ ((r + k : ℕ) : ℝ) ^ k := by
  have hle : ∀ a b : ℕ, Nat.choose b a ≤ b ^ a := by
    intro a
    induction a with
    | zero => intro b; simp
    | succ a iha =>
      intro b
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [Nat.choose_succ_succ]
        have hpow : b ^ a + b ^ (a + 1) ≤ (b + 1) ^ (a + 1) := by
          conv_rhs => rw [pow_succ', add_mul, one_mul]
          have h1 : b ^ (a + 1) ≤ b * (b + 1) ^ a := by
            rw [pow_succ']; exact Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.le_succ b) a)
          have h2 : b ^ a ≤ (b + 1) ^ a := Nat.pow_le_pow_left (Nat.le_succ b) a
          omega
        exact (Nat.add_le_add (iha b) ihb).trans hpow
  have h1 : Nat.choose (r + k) r = Nat.choose (r + k) k := by rw [← Nat.choose_symm_add]
  have h2 : Nat.choose (r + k) r ≤ (r + k) ^ k := by rw [h1]; exact hle k (r + k)
  exact_mod_cast h2

/-- Stars-and-bars counting for `Fin K → Fin (r + 1)` with sum `r`: cardinality `= choose (r + K - 1) r`. -/
private theorem card_fin_sum_eq_choose (K r : ℕ) (hK : 1 ≤ K) :
    Fintype.card {f : Fin K → Fin (r + 1) // ∑ i, (f i : ℕ) = r} = Nat.choose (r + (K - 1)) r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  clear hK
  simp only [Nat.add_sub_cancel]
  induction k generalizing r with
  | zero =>
    have h1 : Fintype.card {f : Fin 1 → Fin (r + 1) // ∑ i, (f i : ℕ) = r} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => ⟨r, Nat.lt_succ_self r⟩, by simp⟩, fun ⟨f, hf⟩ => ?_⟩
      apply Subtype.ext; funext i; fin_cases i
      apply Fin.ext; simpa using hf
    simpa using h1
  | succ k ih =>
    let e : {f : Fin (k + 1 + 1) → Fin (r + 1) // ∑ i, (f i : ℕ) = r} ≃
        Σ a : Fin (r + 1), {g : Fin (k + 1) → Fin (r - a.1 + 1) // ∑ i, (g i : ℕ) = r - a.1} :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨f 0, ⟨fun i => ⟨(f i.succ).1, by
            have hsum := Fin.sum_univ_succ (fun j : Fin (k + 1 + 1) => (f j).1)
            rw [hf] at hsum
            have hle : (f i.succ).1 ≤ ∑ j : Fin (k + 1), (f j.succ).1 :=
              Finset.single_le_sum (f := fun j : Fin (k + 1) => (f j.succ).1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega⟩, by
            have hsum := Fin.sum_univ_succ (fun j : Fin (k + 1 + 1) => (f j).1)
            rw [hf] at hsum; dsimp only; omega⟩⟩
        invFun := fun ⟨a, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons a (fun i => ⟨(g i).1, by omega⟩), by
            rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
            change a.1 + ∑ i : Fin (k + 1), (g i).1 = r; rw [hg]; omega⟩
        left_inv := fun ⟨f, _⟩ => by
          apply Subtype.ext; funext j; refine Fin.cases rfl (fun _ => rfl) j
        right_inv := fun ⟨a, ⟨g, _⟩⟩ => by
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)); funext i; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma,
      Finset.sum_congr rfl (fun (a : Fin (r + 1)) _ => ih (r - a.1))]
    rw [Fin.sum_univ_eq_sum_range (fun a => Nat.choose (r - a + k) (r - a)) (r + 1)]
    have hrev : ∑ a ∈ Finset.range (r + 1), Nat.choose (r - a + k) (r - a) =
        ∑ j ∈ Finset.range (r + 1), Nat.choose (j + k) j := by
      refine Finset.sum_bij (fun a _ => r - a) ?_ ?_ ?_ ?_
      · intro a ha; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega)
      · intro a₁ ha₁ a₂ ha₂ h
        have h1 := Finset.mem_range.mp ha₁; have h2 := Finset.mem_range.mp ha₂; omega
      · intro j hj
        have hjl := Finset.mem_range.mp hj
        exact ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev]
    clear hrev e ih
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, ihr, show r + 1 + (k + 1) = (r + (k + 1)) + 1 by omega,
        Nat.choose_succ_succ, show r + 1 + k = r + (k + 1) by omega]

/-- **Elementary divisor-moment bound at arbitrary integer `K ≥ 1`**:
`∑_{F ∈ M_r(𝔽₂)} K^{ω(F)} ≤ 2^r · Nat.choose (r + (K - 1)) r`. -/
theorem sum_pow_omega_monicDeg (K r : ℕ) (hK : 1 ≤ K) :
    (∑ F : Char2Chowla.Part16.MonicDeg r, K ^ (Char2Chowla.Part17a.irredSupp F.1).card) ≤
      2 ^ r * Nat.choose (r + (K - 1)) r := by
  classical
  let D := {f : Fin K → Fin (r + 1) // ∑ i, (f i : ℕ) = r}
  let Tuples := Σ f : D, ∀ i : Fin K, Char2Chowla.Part16.MonicDeg (f.1 i).1
  let prodOf : Tuples → Char2Chowla.Part16.MonicDeg r := fun ⟨f, A⟩ =>
    ⟨∏ i : Fin K, (A i).1,
      Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => (A i).2.1),
      by rw [Polynomial.natDegree_prod_of_monic Finset.univ _ (fun i _ => (A i).2.1)]
         simp_rw [(fun i => (A i).2.2)]; exact f.2⟩
  have hfib : ∀ F : Char2Chowla.Part16.MonicDeg r,
      K ^ (Char2Chowla.Part17a.irredSupp F.1).card ≤
        ((Finset.univ : Finset Tuples).filter (fun x => prodOf x = F)).card := by
    intro F
    set S := Char2Chowla.Part17a.irredSupp F.1
    have hF0 : F.1 ≠ 0 := F.2.1.ne_zero
    have hSprime : ∀ P ∈ S, Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hSmon : ∀ P ∈ S, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hSprime P hP).ne_zero
    let slot : (S → Fin K) → Fin K → (ZMod 2)[X] := fun c i =>
      ∏ P ∈ S.filter (fun P => ∃ h : P ∈ S, c ⟨P, h⟩ = i), P ^ Char2Chowla.Part17a.mult F.1 P
    have hslot_mon : ∀ c i, (slot c i).Monic := fun c i =>
      Polynomial.monic_prod_of_monic _ _ (fun P hP => (hSmon P (Finset.mem_filter.mp hP).1).pow _)
    have hslot_prod : ∀ c, ∏ i : Fin K, slot c i = F.1 := fun c => by
      rw [Char2Chowla.Part17a.eq_prod_irredSupp hF0]
      dsimp only [slot]
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun P => if h : P ∈ S then c ⟨P, h⟩ else ⟨0, hK⟩)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr ?_ (fun _ _ => rfl))
      ext P; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hP, _, h⟩ => ⟨hP, by rw [dite_eq_left_of_eq_true (eq_true hP)]; exact h⟩,
        fun ⟨hP, h⟩ => ⟨hP, by rw [dite_eq_left_of_eq_true (eq_true hP)] at h; exact ⟨hP, h⟩⟩⟩
    have hslot_deg_sum : ∀ c, ∑ i : Fin K, (slot c i).natDegree = r := fun c => by
      have h := congrArg Polynomial.natDegree (hslot_prod c)
      rw [Polynomial.natDegree_prod_of_monic Finset.univ _ (fun i _ => hslot_mon c i), F.2.2] at h
      exact h
    let emb : (S → Fin K) → Tuples := fun c =>
      ⟨⟨fun i => ⟨(slot c i).natDegree, Nat.lt_succ_of_le (by
          calc (slot c i).natDegree ≤ ∑ j : Fin K, (slot c j).natDegree :=
                Finset.single_le_sum (f := fun j : Fin K => (slot c j).natDegree)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            _ = r := hslot_deg_sum c)⟩, hslot_deg_sum c⟩,
       fun i => ⟨slot c i, hslot_mon c i, rfl⟩⟩
    have hmaps : ∀ c ∈ (Finset.univ : Finset (S → Fin K)),
        emb c ∈ (Finset.univ : Finset Tuples).filter (fun x => prodOf x = F) := fun c _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (hslot_prod c)⟩
    have hinj : ((Finset.univ : Finset (S → Fin K)) : Set (S → Fin K)).InjOn emb := by
      intro c1 _ c2 _ hEq
      have hslot_eq : ∀ i : Fin K, slot c1 i = slot c2 i := fun i =>
        congrArg (fun x : Tuples => (x.2 i).1) hEq
      funext ⟨P, hP⟩
      have hPdvd1 : P ∣ slot c1 (c1 ⟨P, hP⟩) := by
        have hpos := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
        exact dvd_trans (dvd_pow_self P (by omega))
          (Finset.dvd_prod_of_mem (fun Q => Q ^ Char2Chowla.Part17a.mult F.1 Q)
            (Finset.mem_filter.mpr ⟨hP, hP, rfl⟩))
      rw [hslot_eq] at hPdvd1
      obtain ⟨Q, hQ, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod (hSprime P hP) hPdvd1
      have hQmem := Finset.mem_filter.mp hQ
      have heqPQ : P = Q := Char2Chowla.Part17a.prime_dvd_prime_eq (hSprime P hP) (hSprime Q hQmem.1)
        ((hSprime P hP).dvd_of_dvd_pow hPQ)
      subst heqPQ; exact hQmem.2.2.symm
    calc K ^ S.card = (Finset.univ : Finset (S → Fin K)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      _ ≤ _ := Finset.card_le_card_of_injOn emb hmaps hinj
  have hsum_card : (∑ F : Char2Chowla.Part16.MonicDeg r,
        ((Finset.univ : Finset Tuples).filter (fun x => prodOf x = F)).card) = Fintype.card Tuples := by
    simp_rw [Finset.card_eq_sum_ones]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
  have hcard_Tuples : Fintype.card Tuples = 2 ^ r * Nat.choose (r + (K - 1)) r := by
    rw [Fintype.card_sigma]
    have hpt : ∀ f : D, Fintype.card (∀ i : Fin K, Char2Chowla.Part16.MonicDeg (f.1 i).1) = 2 ^ r := by
      intro f
      rw [Fintype.card_pi]
      simp_rw [Char2Chowla.Part16.card_monic_deg_zmod2]
      rw [Finset.prod_pow_eq_pow_sum, f.2]
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, card_fin_sum_eq_choose K r hK]
  calc _ ≤ ∑ F : Char2Chowla.Part16.MonicDeg r,
            ((Finset.univ : Finset Tuples).filter (fun x => prodOf x = F)).card :=
        Finset.sum_le_sum (fun F _ => hfib F)
    _ = 2 ^ r * Nat.choose (r + (K - 1)) r := by rw [hsum_card, hcard_Tuples]

end ConstantsAndDivisorMoment

/-! ## §2. General Box Hypercube VdC Engine (Serving Both Even and Odd Degrees) -/

section GeneralHypercubeVdC

open scoped Classical

/-- The subset of primes `P ∈ S_b` where shift `(sh₁, sh₂)` falls in `W_P` mod `P`. -/
noncomputable def badSetHyper (S_b : Finset (ZMod 2)[X]) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (sh₁ sh₂ : (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  S_b.filter (fun P => ∃ ν ∈ V, P ∣ (sh₁ + Char2Chowla.Part5.split0 ν) ∧
    P ∣ (sh₂ + Char2Chowla.Part5.split1 ν))

/-- General box hypercube correlation sum `C_V(sh₁, sh₂)` on `(a₀, b₀) + V_{mA} × V_{mB}`. -/
noncomputable def corrSumHyperBox (mA mB : ℕ) (a0 b0 F₁ δ₁ : (ZMod 2)[X])
    (V' : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V']
    (S_b : Finset (ZMod 2)[X]) (sh₁ sh₂ : (ZMod 2)[X]) : ℤ :=
  ∑ a : Polynomial.degreeLT (ZMod 2) mA,
    ∑ b : Polynomial.degreeLT (ZMod 2) mB,
      ∏ P ∈ S_b, chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P (a.1 + a0) (b.1 + b0)

theorem abs_corrSumHyperBox_le_pow (mA mB : ℕ) (a0 b0 F₁ δ₁ : (ZMod 2)[X])
    (V' : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V']
    (S_b : Finset (ZMod 2)[X]) (sh₁ sh₂ : (ZMod 2)[X]) :
    |corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b sh₁ sh₂| ≤ (2 : ℤ) ^ (mA + mB) := by
  unfold corrSumHyperBox
  have hterm : ∀ (a : Polynomial.degreeLT (ZMod 2) mA) (b : Polynomial.degreeLT (ZMod 2) mB),
      |∏ P ∈ S_b, chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P (a.1 + a0) (b.1 + b0)| ≤ 1 := fun a b => by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun P _ => abs_chiPHyperShift_le_one F₁ δ₁ V' sh₁ sh₂ P _ _)).trans_eq Finset.prod_const_one
  calc _ ≤ ∑ _a : Polynomial.degreeLT (ZMod 2) mA, ∑ _b : Polynomial.degreeLT (ZMod 2) mB, (1 : ℤ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => hterm a b))))
    _ = (2 : ℤ) ^ mA * (2 : ℤ) ^ mB := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]
    _ = (2 : ℤ) ^ (mA + mB) := by rw [← pow_add]

/-- **Step 3 (CRT Fourier completion via `W_d`)** on any box `V_{mA} × V_{mB}` with `mB ≤ mA ≤ deg F_b`. -/
theorem abs_corrSumHyperBox_le_wd {mA mB : ℕ} {a0 b0 F₁ sh₁ sh₂ : (ZMod 2)[X]}
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hF₁ : F₁ ≠ 0) (hmA1 : 1 ≤ mA) (hmBmA : mB ≤ mA)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ hypercubeBadPoly V)))
    (hdb_ge : mA ≤ (∏ P ∈ S_b, P).natDegree) :
    |corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b sh₁ sh₂| ≤
      (2 ^ (Module.finrank (ZMod 2) V + 2) : ℤ) ^ S_b.card * (2 : ℤ) ^ (∏ P ∈ S_b, P).natDegree *
        (2 : ℤ) ^ (∑ P ∈ badSetHyper S_b V sh₁ sh₂, P.natDegree) := by
  set d := Module.finrank (ZMod 2) V
  set F_b := ∏ P ∈ S_b, P
  have hSb_prime : ∀ P ∈ S_b, Prime P := fun P hP =>
    Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hP)).1
  have hSb_mon : ∀ P ∈ S_b, P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hSb_prime P hP).ne_zero
  have hSb_deg : ∀ P ∈ S_b, 1 ≤ P.natDegree := fun P hP =>
    Irreducible.natDegree_pos (hSb_prime P hP).irreducible
  have hSb_cop : ∀ P ∈ S_b, ∀ Q ∈ S_b, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hSb_prime P hP).ne_zero).mpr
      (fun D hD1 hD2 hDp => hne ((Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime P hP) hD1).symm.trans
        (Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime Q hQ) hD2)))).isCoprime
  have hFb_mon : F_b.Monic := Polynomial.monic_prod_of_monic S_b _ hSb_mon
  have hFb_deg1 : 1 ≤ F_b.natDegree := by omega
  have hFb_deg_sum : F_b.natDegree = ∑ P ∈ S_b, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S_b _ hSb_mon
  let G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    ∏ P ∈ S_b, chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P A B
  have hG_per : ∀ A B, G A B = G (A %ₘ F_b) (B %ₘ F_b) := fun A B => by
    dsimp only [G]
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPF : P ∣ F_b := Finset.dvd_prod_of_mem (fun Q => Q) hP
    rw [chiPHyperShift_modByMonic F₁ δ₁ V' sh₁ sh₂ P A B,
      chiPHyperShift_modByMonic F₁ δ₁ V' sh₁ sh₂ P (A %ₘ F_b) (B %ₘ F_b),
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF,
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF]
  obtain ⟨e, _, hfac⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S_b
    (chiPHyperShift F₁ δ₁ V' sh₁ sh₂) hSb_mon hSb_deg hSb_cop
    (fun P _ => chiPHyperShift_modByMonic F₁ δ₁ V' sh₁ sh₂ P)
  set B : ℤ := (2 ^ (d + 2) : ℤ) ^ S_b.card * (2 : ℤ) ^ F_b.natDegree *
    (2 : ℤ) ^ (∑ P ∈ badSetHyper S_b V sh₁ sh₂, P.natDegree)
  have hwalsh_le : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F_b G v w| ≤ B := by
    intro v w
    have hcw : Char2Chowla.Part17g.walsh2 F_b G v w =
        Char2Chowla.Part17e.crtWalsh S_b (chiPHyperShift F₁ δ₁ V' sh₁ sh₂) v w := by
      unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh; rw [Finset.sum_comm]
    rw [hcw, hfac v w, Finset.abs_prod]
    have hpt : ∀ P ∈ S_b,
        |Char2Chowla.Part17e.localWalsh P (chiPHyperShift F₁ δ₁ V' sh₁ sh₂)
          ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
        (2 ^ (d + 2) : ℤ) * (2 : ℤ) ^ P.natDegree *
          (if P ∈ badSetHyper S_b V sh₁ sh₂ then (2 : ℤ) ^ P.natDegree else 1) := by
      intro P hP
      by_cases hbad : P ∈ badSetHyper S_b V sh₁ sh₂
      · simp only [hbad, ↓reduceIte]
        have htriv := Char2Chowla.Part17g.abs_localWalsh_le_card_sq
          (chiPHyperShift F₁ δ₁ V' sh₁ sh₂)
          (abs_chiPHyperShift_le_one F₁ δ₁ V' sh₁ sh₂ P) ((v * e P) %ₘ P) ((w * e P) %ₘ P)
        have h1le : (1 : ℤ) ≤ (2 ^ (d + 2) : ℤ) := by
          exact_mod_cast Nat.one_le_pow (d + 2) 2 (by decide)
        have hsq : (2 : ℤ) ^ (2 * P.natDegree) = (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree := by
          rw [← pow_add]; congr 1; omega
        refine htriv.trans ?_
        rw [hsq, mul_assoc]
        exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h1le (by positivity))
      · simp only [hbad, ↓reduceIte, mul_one]
        have hmem := Finset.mem_filter.mp (hSb hP)
        have hP1 : P ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos (hSb_prime P hP) hF₁).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
            (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).1)
        have hP2 : ¬ (P ^ 2 ∣ F₁) := fun h2 => by
          have hm2 := (Char2Chowla.Part17a.pow_dvd_iff_mult_le (hSb_prime P hP) hF₁ 2).mp h2
          have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).2; omega
        have hnotW : ¬ ∃ ν ∈ V, P ∣ (sh₁ + Char2Chowla.Part5.split0 ν) ∧
            P ∣ (sh₂ + Char2Chowla.Part5.split1 ν) := fun h => hbad (Finset.mem_filter.mpr ⟨hP, h⟩)
        exact abs_localWalsh_chiPHyperShift_le hV'le hδ₁V hδ₁not hsplit (hSb_mon P hP)
          (hSb_prime P hP).irreducible hP1 hP2 hmem.2 hnotW _ _
    calc ∏ P ∈ S_b, |Char2Chowla.Part17e.localWalsh P (chiPHyperShift F₁ δ₁ V' sh₁ sh₂)
            ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
        ≤ ∏ P ∈ S_b, ((2 ^ (d + 2) : ℤ) * (2 : ℤ) ^ P.natDegree *
            (if P ∈ badSetHyper S_b V sh₁ sh₂ then (2 : ℤ) ^ P.natDegree else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt
      _ = (2 ^ (d + 2) : ℤ) ^ S_b.card * (2 : ℤ) ^ (∑ P ∈ S_b, P.natDegree) *
            ∏ P ∈ S_b, (if P ∈ badSetHyper S_b V sh₁ sh₂ then (2 : ℤ) ^ P.natDegree else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = B := by
          have hfilt : (∏ P ∈ S_b, if P ∈ badSetHyper S_b V sh₁ sh₂ then (2 : ℤ) ^ P.natDegree else 1) =
              (2 : ℤ) ^ (∑ P ∈ badSetHyper S_b V sh₁ sh₂, P.natDegree) := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (show badSetHyper S_b V sh₁ sh₂ ⊆ S_b from Finset.filter_subset _ _),
              Finset.prod_pow_eq_pow_sum]
          rw [hfilt, ← hFb_deg_sum]
  have hfour := Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hFb_mon hFb_deg1 G hG_per
    hdb_ge (by omega : mB ≤ F_b.natDegree) a0 b0
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (2 * F_b.natDegree) := by positivity
  have hmul : (2 : ℤ) ^ (2 * F_b.natDegree) * |corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b sh₁ sh₂| ≤
      (2 : ℤ) ^ (2 * F_b.natDegree) * B := by
    conv_lhs => rw [← abs_of_pos h2pos, ← abs_mul]
    change |(2 : ℤ) ^ (2 * F_b.natDegree) * ∑ a : _, ∑ b : _, G _ _| ≤ _
    rw [hfour, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (mA + mB))]
    have hsum_le : |∑ v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - mA),
        ∑ w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - mB),
          Char2Chowla.Part17g.walsh2 F_b G v.1 w.1 *
            Char2Chowla.Part17d.resChar F_b (v.1 * a0) *
            Char2Chowla.Part17d.resChar F_b (w.1 * b0)| ≤
        (2 : ℤ) ^ (F_b.natDegree - mA) * (2 : ℤ) ^ (F_b.natDegree - mB) * B := by
      calc _ ≤ ∑ _v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - mA),
              ∑ _w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - mB), B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => by
                rw [abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one,
                  Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one]
                exact hwalsh_le v.1 w.1))))
        _ = _ := by simp [Char2Chowla.Part16.card_degreeLT_zmod2, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    have hexp : (2 : ℤ) ^ (mA + mB) * ((2 : ℤ) ^ (F_b.natDegree - mA) * (2 : ℤ) ^ (F_b.natDegree - mB)) =
        (2 : ℤ) ^ (2 * F_b.natDegree) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ = ((2 : ℤ) ^ (mA + mB) * ((2 : ℤ) ^ (F_b.natDegree - mA) * (2 : ℤ) ^ (F_b.natDegree - mB))) * B := by ring
      _ = _ := by rw [hexp]
  exact le_of_mul_le_mul_left hmul h2pos

/-- **Step 4 (Bad-shift fiber count `N_V(Q)`)**:
`N_V(Q) ≤ (2^d)^{|Q|} · (2^{α + β} · 2^{-2 δ_Q} + 1)` whenever `β ≤ α`. -/
theorem card_hyperBadShift_fiber_le {α β : ℕ} (hβα : β ≤ α) (hαβ : α ≤ β + 1)
    {F_a : (ZMod 2)[X]} (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (S_b Q : Finset (ZMod 2)[X]) (hQprime : ∀ P ∈ Q, Prime P) (hQcop : ∀ P ∈ Q, IsCoprime F_a P) :
    let T := Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β
    let δQ := ∑ P ∈ Q, P.natDegree
    (((Finset.univ : Finset T).filter
        (fun t => Q ⊆ badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1))).card : ℝ) ≤
      ((2 : ℝ) ^ Module.finrank (ZMod 2) V) ^ Q.card *
        ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) := by
  intro T δQ
  set MQ := ∏ P ∈ Q, P
  have hQmon : ∀ P ∈ Q, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hQprime P hP).ne_zero
  have hMQ_mon : MQ.Monic := Polynomial.monic_prod_of_monic Q _ hQmon
  have hMQ_deg : MQ.natDegree = δQ := Polynomial.natDegree_prod_of_monic Q _ hQmon
  let Choices := Q → hypercubeFinset V
  let fib : Choices → Finset T := fun φ =>
    Finset.univ.filter (fun t =>
      ∀ P : Q, P.1 ∣ F_a * t.1.1 + Char2Chowla.Part5.split0 (φ P).1 ∧
        P.1 ∣ F_a * t.2.1 + Char2Chowla.Part5.split1 (φ P).1)
  have hcover : (Finset.univ : Finset T).filter
      (fun t => Q ⊆ badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1)) ⊆
      (Finset.univ : Finset Choices).biUnion fib := by
    intro t ht
    have hQt := (Finset.mem_filter.mp ht).2
    have hch : ∀ P : Q, ∃ ν ∈ hypercubeFinset V,
        P.1 ∣ F_a * t.1.1 + Char2Chowla.Part5.split0 ν ∧
        P.1 ∣ F_a * t.2.1 + Char2Chowla.Part5.split1 ν := fun P => by
      obtain ⟨ν, hνV, h1, h2⟩ := (Finset.mem_filter.mp (hQt P.2)).2
      exact ⟨ν, (mem_hypercubeFinset V ν).mpr hνV, h1, h2⟩
    let φ : Choices := fun P => ⟨(hch P).choose, (hch P).choose_spec.1⟩
    exact Finset.mem_biUnion.mpr ⟨φ, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P => (hch P).choose_spec.2⟩⟩
  have hfib_card : ∀ φ : Choices,
      ((fib φ).card : ℝ) ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1 := by
    intro φ
    by_cases hne : (fib φ).Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have hdvd_diff : ∀ t ∈ fib φ, MQ ∣ (t.1.1 + t0.1.1) ∧ MQ ∣ (t.2.1 + t0.2.1) := by
        intro t ht
        have ht' := (Finset.mem_filter.mp ht).2
        have ht0' := (Finset.mem_filter.mp ht0).2
        have hP_dvd : ∀ P ∈ Q, P ∣ (t.1.1 + t0.1.1) ∧ P ∣ (t.2.1 + t0.2.1) := by
          intro P hP
          have h1 : F_a * (t.1.1 + t0.1.1) =
              (F_a * t.1.1 + Char2Chowla.Part5.split0 (φ ⟨P, hP⟩).1) +
              (F_a * t0.1.1 + Char2Chowla.Part5.split0 (φ ⟨P, hP⟩).1) := by
            linear_combination -(Char2Chowla.Part5.split0 (φ ⟨P, hP⟩).1) * Char2Chowla.Part17d.two_eq_zero_poly
          have h2 : F_a * (t.2.1 + t0.2.1) =
              (F_a * t.2.1 + Char2Chowla.Part5.split1 (φ ⟨P, hP⟩).1) +
              (F_a * t0.2.1 + Char2Chowla.Part5.split1 (φ ⟨P, hP⟩).1) := by
            linear_combination -(Char2Chowla.Part5.split1 (φ ⟨P, hP⟩).1) * Char2Chowla.Part17d.two_eq_zero_poly
          exact ⟨(hQcop P hP).symm.dvd_of_dvd_mul_left (by rw [h1]; exact dvd_add (ht' ⟨P, hP⟩).1 (ht0' ⟨P, hP⟩).1),
            (hQcop P hP).symm.dvd_of_dvd_mul_left (by rw [h2]; exact dvd_add (ht' ⟨P, hP⟩).2 (ht0' ⟨P, hP⟩).2)⟩
        exact ⟨(Char2Chowla.Part17a.prod_primes_dvd_iff Q hQprime _).mpr (fun P hP => (hP_dvd P hP).1),
          (Char2Chowla.Part17a.prod_primes_dvd_iff Q hQprime _).mpr (fun P hP => (hP_dvd P hP).2)⟩
      by_cases hle : δQ ≤ β
      · set W := Polynomial.degreeLT (ZMod 2) (α - δQ) × Polynomial.degreeLT (ZMod 2) (β - δQ)
        let g : T → W := fun t =>
          (⟨(t.1.1 + t0.1.1) /ₘ MQ, by
            rw [← hMQ_deg]; exact Char2Chowla.Part17g.divByMonic_mem_degreeLT hMQ_mon (by rw [hMQ_deg]; omega) _ (add_mem t.1.2 t0.1.2)⟩,
           ⟨(t.2.1 + t0.2.1) /ₘ MQ, by
            rw [← hMQ_deg]; exact Char2Chowla.Part17g.divByMonic_mem_degreeLT hMQ_mon (by rw [hMQ_deg]; omega) _ (add_mem t.2.2 t0.2.2)⟩)
        have hinj : ((fib φ : Set T)).InjOn g := by
          intro t1 ht1 t2 ht2 hEq
          have h1 := congrArg (fun p : W => p.1.1) hEq
          have h2 := congrArg (fun p : W => p.2.1) hEq
          dsimp only [g] at h1 h2
          have hd1 := hdvd_diff t1 (Finset.mem_coe.mp ht1)
          have hd2 := hdvd_diff t2 (Finset.mem_coe.mp ht2)
          have hmul : ∀ p : (ZMod 2)[X], MQ ∣ p → p = MQ * (p /ₘ MQ) := fun p hp => by
            have := Polynomial.modByMonic_add_div p MQ
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hMQ_mon).mpr hp, zero_add] at this
            exact this.symm
          exact Prod.ext
            (Subtype.ext (add_right_cancel (by rw [hmul _ hd1.1, hmul _ hd2.1, h1])))
            (Subtype.ext (add_right_cancel (by rw [hmul _ hd1.2, hmul _ hd2.2, h2])))
        have hcard : (fib φ).card ≤ 2 ^ (α + β - 2 * δQ) := by
          calc (fib φ).card ≤ (Finset.univ : Finset W).card :=
                Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
            _ = 2 ^ (α - δQ) * 2 ^ (β - δQ) := by
                rw [Finset.card_univ, Fintype.card_prod,
                  Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2]
            _ = 2 ^ (α + β - 2 * δQ) := by rw [← pow_add]; congr 1; omega
        have hpow_eq : ((2 ^ (α + β - 2 * δQ) : ℕ) : ℝ) =
            (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) := by
          have hsub : ((α + β - 2 * δQ : ℕ) : ℝ) = ((α + β : ℕ) : ℝ) + -(2 * (δQ : ℝ)) := by
            rw [Nat.cast_sub (by omega : 2 * δQ ≤ α + β)]; push_cast; ring
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hsub,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        calc ((fib φ).card : ℝ) ≤ ((2 ^ (α + β - 2 * δQ) : ℕ) : ℝ) := by exact_mod_cast hcard
          _ = (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) := hpow_eq
          _ ≤ _ := by linarith
      · have hsub : fib φ ⊆ {t0} := by
          intro t ht
          have hd := hdvd_diff t ht
          have h2 : t.2.1 + t0.2.1 = 0 := Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hMQ_mon
            (Char2Chowla.Part17g.mem_degreeLT_mono (add_mem t.2.2 t0.2.2) (by rw [hMQ_deg]; omega)) hd.2
          have h1 : t.1.1 + t0.1.1 = 0 :=
            Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hMQ_mon
              (Char2Chowla.Part17g.mem_degreeLT_mono (add_mem t.1.2 t0.1.2) (by rw [hMQ_deg]; omega)) hd.1
          rw [Finset.mem_singleton]
          exact Prod.ext (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h1))
            (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h2))
        have hc1 : ((fib φ).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton t0)
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hcard_ch : (Fintype.card Choices : ℝ) = ((2 : ℝ) ^ Module.finrank (ZMod 2) V) ^ Q.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, card_hypercubeFinset V]
    push_cast; rfl
  calc (((Finset.univ : Finset T).filter
          (fun t => Q ⊆ badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1))).card : ℝ)
      ≤ (((Finset.univ : Finset Choices).biUnion fib).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ φ : Choices, ((fib φ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _φ : Choices, ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) :=
        Finset.sum_le_sum (fun φ _ => hfib_card φ)
    _ = ((2 : ℝ) ^ Module.finrank (ZMod 2) V) ^ Q.card *
          ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ch]

/-- **Unconditional `Π_d ≤ 2^{ω_b}`**: because every good prime `P ∈ S_b` satisfies `d ≤ deg P`
(`2^d ≤ q_P`), `∑_{Q ⊆ S_b} (2^d)^{|Q|} · 2^{-deg Q} = ∏_{P ∈ S_b} (1 + 2^d / q_P) ≤ 2^{|S_b|}`,
and `∑_{Q ⊆ S_b} (2^d)^{|Q|} = (1 + 2^d)^{|S_b|}`. -/
theorem hyper_powerset_sum_bounds (d : ℕ) (S_b : Finset (ZMod 2)[X])
    (hdeg_ge : ∀ P ∈ S_b, d ≤ P.natDegree) :
    (∑ Q ∈ S_b.powerset, ((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ S_b.card ∧
    (∑ Q ∈ S_b.powerset, ((2 : ℝ) ^ d) ^ Q.card) = (1 + (2 : ℝ) ^ d) ^ S_b.card := by
  have hprod : ∀ (f : (ZMod 2)[X] → ℝ) (S : Finset (ZMod 2)[X]),
      (∑ Q ∈ S.powerset, ∏ P ∈ Q, f P) = ∏ P ∈ S, (1 + f P) := by
    intro f S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih,
        Finset.sum_image (fun x _ y _ h => by
          have := congrArg (fun T => T.erase a) h
          rw [Finset.erase_insert (fun h1 => ha (Finset.mem_powerset.mp ‹x ∈ S.powerset› h1)),
            Finset.erase_insert (fun h2 => ha (Finset.mem_powerset.mp ‹y ∈ S.powerset› h2))] at this
          exact this)]
      · have h2 : (∑ Q ∈ S.powerset, ∏ P ∈ insert a Q, f P) = f a * ∑ Q ∈ S.powerset, ∏ P ∈ Q, f P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun Q hQ =>
            Finset.prod_insert (fun haQ => ha (Finset.mem_powerset.mp hQ haQ)))
        rw [h2]; ring
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a Q))
  constructor
  · have hpow_prod : ∀ R : Finset (ZMod 2)[X],
        (2 : ℝ) ^ (-((∑ P ∈ R, P.natDegree : ℕ) : ℝ)) = ∏ P ∈ R, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
      intro R
      induction R using Finset.induction_on with
      | empty => simp
      | insert a R ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add, neg_add,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), ih]
    have hrewrite : (∑ Q ∈ S_b.powerset, ((2 : ℝ) ^ d) ^ Q.card *
        (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) =
        ∏ P ∈ S_b, (1 + (2 : ℝ) ^ d * (2 : ℝ) ^ (-(P.natDegree : ℝ))) := by
      rw [← hprod (fun P => (2 : ℝ) ^ d * (2 : ℝ) ^ (-(P.natDegree : ℝ))) S_b]
      refine Finset.sum_congr rfl (fun Q _ => by rw [Finset.prod_mul_distrib, Finset.prod_const, hpow_prod])
    rw [hrewrite]
    calc ∏ P ∈ S_b, (1 + (2 : ℝ) ^ d * (2 : ℝ) ^ (-(P.natDegree : ℝ)))
        ≤ ∏ _P ∈ S_b, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => ?_)
          have hle : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(P.natDegree : ℝ)) ≤ 1 := by
            rw [← Real.rpow_natCast 2 d, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have hexp : (d : ℝ) + -(P.natDegree : ℝ) ≤ 0 := by
              have : (d : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hdeg_ge P hP
              linarith
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp).trans_eq (Real.rpow_zero 2)
          linarith
      _ = (2 : ℝ) ^ S_b.card := by simp
  · calc ∑ Q ∈ S_b.powerset, ((2 : ℝ) ^ d) ^ Q.card
        = ∑ Q ∈ S_b.powerset, ∏ _P ∈ Q, ((2 : ℝ) ^ d) :=
          Finset.sum_congr rfl (fun _ _ => by rw [Finset.prod_const])
      _ = ∏ _P ∈ S_b, (1 + (2 : ℝ) ^ d) := hprod (fun _ => (2 : ℝ) ^ d) S_b
      _ = (1 + (2 : ℝ) ^ d) ^ S_b.card := by simp

private lemma hyper_step4_sums {α β Δ : ℕ} (hβα : β ≤ α) (hαβ : α ≤ β + 1) {F_a : (ZMod 2)[X]}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (S_b : Finset (ZMod 2)[X]) (hSb_prime : ∀ P ∈ S_b, Prime P)
    (hSb_cop : ∀ P ∈ S_b, IsCoprime F_a P)
    (hdeg_ge : ∀ P ∈ S_b, Module.finrank (ZMod 2) V ≤ P.natDegree) :
    let d := Module.finrank (ZMod 2) V
    let T := Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β
    let degB : T → ℕ := fun t => ∑ P ∈ badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1), P.natDegree
    (∑ t ∈ (Finset.univ : Finset T).filter (fun t => degB t ≤ Δ), (2 : ℝ) ^ (degB t)) ≤
      (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ S_b.card + (1 + (2 : ℝ) ^ d) ^ S_b.card * (2 : ℝ) ^ Δ ∧
    (((Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ) ≤
      (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card + (1 + (2 : ℝ) ^ d) ^ S_b.card := by
  intro d T degB
  have hpow := hyper_powerset_sum_bounds d S_b hdeg_ge
  have hfib_le : ∀ Q ∈ S_b.powerset,
      (((Finset.univ : Finset T).filter (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q)).card : ℝ) ≤
      ((2 : ℝ) ^ d) ^ Q.card * ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) + 1) := by
    intro Q hQ
    have hQsub : Q ⊆ S_b := Finset.mem_powerset.mp hQ
    have hsub : (Finset.univ : Finset T).filter (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q) ⊆
        (Finset.univ : Finset T).filter (fun t => Q ⊆ badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1)) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2 ▸ subset_rfl⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
      (card_hyperBadShift_fiber_le hβα hαβ V S_b Q (fun P hP => hSb_prime P (hQsub hP))
        (fun P hP => hSb_cop P (hQsub hP)))
  constructor
  · set Ps := S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ)
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun t : T => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1)) (t := Ps)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        (Finset.mem_filter.mp ht).2⟩)]
    have hterm : ∀ Q ∈ Ps,
        (∑ t ∈ ((Finset.univ : Finset T).filter (fun t => degB t ≤ Δ)).filter
          (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q), (2 : ℝ) ^ (degB t)) ≤
        (2 : ℝ) ^ (α + β) * (((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
          ((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ Δ := by
      intro Q hQ
      have hQdeg : ∑ P ∈ Q, P.natDegree ≤ Δ := (Finset.mem_filter.mp hQ).2
      have hsub : ((Finset.univ : Finset T).filter (fun t => degB t ≤ Δ)).filter
          (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q) ⊆
          (Finset.univ : Finset T).filter (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q) :=
        fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      have hconst : (∑ t ∈ ((Finset.univ : Finset T).filter (fun t => degB t ≤ Δ)).filter
          (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q), (2 : ℝ) ^ (degB t)) =
          ((((Finset.univ : Finset T).filter (fun t => degB t ≤ Δ)).filter
            (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q)).card : ℝ) *
          (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) := by
        calc _ = ∑ _t ∈ ((Finset.univ : Finset T).filter (fun t => degB t ≤ Δ)).filter
              (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q), (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) :=
              Finset.sum_congr rfl (fun t ht => by dsimp only [degB]; rw [(Finset.mem_filter.mp ht).2])
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      set δQ := ∑ P ∈ Q, P.natDegree
      have hpow_mul : (2 : ℝ) ^ (-(2 * (δQ : ℝ))) * (2 : ℝ) ^ δQ = (2 : ℝ) ^ (-(δQ : ℝ)) := by
        rw [← Real.rpow_natCast 2 δQ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have h2le : (2 : ℝ) ^ δQ ≤ (2 : ℝ) ^ Δ := pow_le_pow_right₀ (by norm_num) hQdeg
      calc _ ≤ (((2 : ℝ) ^ d) ^ Q.card * ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1)) * (2 : ℝ) ^ δQ :=
            mul_le_mul_of_nonneg_right
              (le_trans (by exact_mod_cast Finset.card_le_card hsub) (hfib_le Q (Finset.mem_filter.mp hQ).1))
              (by positivity)
        _ = (2 : ℝ) ^ (α + β) * (((2 : ℝ) ^ d) ^ Q.card * ((2 : ℝ) ^ (-(2 * (δQ : ℝ))) * (2 : ℝ) ^ δQ)) +
              ((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ δQ := by ring
        _ ≤ _ := by rw [hpow_mul]; gcongr
    calc _ ≤ ∑ Q ∈ Ps, ((2 : ℝ) ^ (α + β) * (((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            ((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ Δ) := Finset.sum_le_sum hterm
      _ ≤ ∑ Q ∈ S_b.powerset, ((2 : ℝ) ^ (α + β) * (((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            ((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ Δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hpow.2]
          linarith [mul_le_mul_of_nonneg_left hpow.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (α + β))]
  · set Ps := S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ))
    have hcard_eq : (((Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ) =
        ∑ t ∈ (Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ)), (1 : ℝ) := by simp
    rw [hcard_eq, ← Finset.sum_fiberwise_of_maps_to
      (g := fun t : T => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1)) (t := Ps)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        (Finset.mem_filter.mp ht).2⟩)]
    have hterm : ∀ Q ∈ Ps,
        (∑ _t ∈ ((Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ))).filter
          (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q), (1 : ℝ)) ≤
        (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) *
          (((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
          ((2 : ℝ) ^ d) ^ Q.card := by
      intro Q hQ
      have hQgt : Δ < ∑ P ∈ Q, P.natDegree := Nat.lt_of_not_le (Finset.mem_filter.mp hQ).2
      have hsub : ((Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ))).filter
          (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q) ⊆
          (Finset.univ : Finset T).filter (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q) :=
        fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      set δQ := ∑ P ∈ Q, P.natDegree
      have hexp : (2 : ℝ) ^ (-(2 * (δQ : ℝ))) ≤ (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ (-(δQ : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (Δ : ℝ) < (δQ : ℝ) := by exact_mod_cast hQgt
        linarith
      calc _ = ((((Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ))).filter
            (fun t => badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1) = Q)).card : ℝ) := by simp
        _ ≤ ((2 : ℝ) ^ d) ^ Q.card * ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub) (hfib_le Q (Finset.mem_filter.mp hQ).1)
        _ ≤ ((2 : ℝ) ^ d) ^ Q.card * ((2 : ℝ) ^ (α + β) * ((2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ (-(δQ : ℝ))) + 1) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ ∑ Q ∈ Ps, ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) *
            (((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            ((2 : ℝ) ^ d) ^ Q.card) := Finset.sum_le_sum hterm
      _ ≤ ∑ Q ∈ S_b.powerset, ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) *
            (((2 : ℝ) ^ d) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            ((2 : ℝ) ^ d) ^ Q.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpow.2]
          linarith [mul_le_mul_of_nonneg_left hpow.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)))]

/-- **Steps 1–2 (Hypercube box Cauchy–Schwarz)**:
`Sval² ≤ 2^{2 d_a} · ∑_{t ∈ T} |corrSumHyperBox ... (F_a · t)|`. -/
private theorem hypercube_vdc_cauchy_schwarz_box {mA mB d_a : ℕ} {a0 b0 F₁ δ₁ F_a : (ZMod 2)[X]}
    (V' : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V']
    (hmBmA : mB ≤ mA) (hda_mB : d_a ≤ mB) (hFa_deg : F_a.natDegree = d_a)
    (S_b : Finset (ZMod 2)[X]) (Sval : ℤ) (fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hfa_abs : ∀ A B, |fa A B| ≤ 1)
    (hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B)
    (hS_box : Sval = ∑ x : Polynomial.degreeLT (ZMod 2) mA × Polynomial.degreeLT (ZMod 2) mB,
      fa (x.1.1 + a0) (x.2.1 + b0) *
      ∏ P ∈ S_b, chiPHyper F₁ δ₁ V' P (x.1.1 + a0) (x.2.1 + b0)) :
    Sval ^ 2 ≤ (2 : ℤ) ^ (2 * d_a) *
      ∑ t : Polynomial.degreeLT (ZMod 2) (mA - d_a) × Polynomial.degreeLT (ZMod 2) (mB - d_a),
        |corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * t.1.1) (F_a * t.2.1)| := by
  set U := Polynomial.degreeLT (ZMod 2) mA × Polynomial.degreeLT (ZMod 2) mB
  set T := Polynomial.degreeLT (ZMod 2) (mA - d_a) × Polynomial.degreeLT (ZMod 2) (mB - d_a)
  let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => ∏ P ∈ S_b, chiPHyper F₁ δ₁ V' P A B
  have hmul_deg : ∀ {t : (ZMod 2)[X]} {n : ℕ}, t ∈ Polynomial.degreeLT (ZMod 2) (n - d_a) →
      d_a ≤ n → F_a * t ∈ Polynomial.degreeLT (ZMod 2) n := by
    intro t n ht hdn; rw [Polynomial.mem_degreeLT]
    by_cases h0 : F_a * t = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
      have htdeg : t.natDegree < n - d_a := by
        have h := Polynomial.mem_degreeLT.mp ht; rw [Polynomial.degree_eq_natDegree ht0] at h
        exact WithBot.coe_lt_coe.mp h
      have hlt : F_a.natDegree + t.natDegree < n := by rw [hFa_deg]; omega
      rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (lt_of_le_of_lt Polynomial.natDegree_mul_le hlt)
  let shiftU : T → U := fun t =>
    (⟨F_a * t.1.1, hmul_deg t.1.2 (by omega)⟩, ⟨F_a * t.2.1, hmul_deg t.2.2 hda_mB⟩)
  have hS_shift : ∀ t : T, Sval = ∑ x : U, fa (x.1.1 + a0) (x.2.1 + b0) *
      fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1) := fun t => by
    rw [hS_box]
    refine (Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)).symm
    have h1 : ((Equiv.addRight (shiftU t)) x).1.1 + a0 = x.1.1 + a0 + F_a * t.1.1 := by
      change (x.1.1 + F_a * t.1.1) + a0 = _; ring
    have h2 : ((Equiv.addRight (shiftU t)) x).2.1 + b0 = x.2.1 + b0 + F_a * t.2.1 := by
      change (x.2.1 + F_a * t.2.1) + b0 = _; ring
    rw [h1, h2, hfa_inv]
  have hexpand : (∑ x : U, (∑ t : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1)) ^ 2) =
      (Fintype.card T : ℤ) * ∑ δ : T, corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * δ.1.1) (F_a * δ.2.1) := by
    have hsq : ∀ x : U, (∑ t : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1)) ^ 2 =
        ∑ t : T, ∑ t' : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1) *
          fb (x.1.1 + a0 + F_a * t'.1.1) (x.2.1 + b0 + F_a * t'.2.1) := fun x => by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
    simp_rw [hsq]; rw [Finset.sum_comm]
    have hswap : ∀ t : T, (∑ x : U, ∑ t' : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1) *
        fb (x.1.1 + a0 + F_a * t'.1.1) (x.2.1 + b0 + F_a * t'.2.1)) =
        ∑ δ : T, corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * δ.1.1) (F_a * δ.2.1) := fun t => by
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun t' => ?_)
      have hre : (∑ x : U, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1) *
          fb (x.1.1 + a0 + F_a * t'.1.1) (x.2.1 + b0 + F_a * t'.2.1)) =
          ∑ x : U, fb (x.1.1 + a0) (x.2.1 + b0) *
            fb (x.1.1 + a0 + F_a * (t' + t).1.1) (x.2.1 + b0 + F_a * (t' + t).2.1) := by
        refine Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)
        change fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1) *
            fb (x.1.1 + a0 + F_a * t'.1.1) (x.2.1 + b0 + F_a * t'.2.1) =
          fb (x.1.1 + F_a * t.1.1 + a0) (x.2.1 + F_a * t.2.1 + b0) *
            fb (x.1.1 + F_a * t.1.1 + a0 + F_a * (t'.1.1 + t.1.1))
               (x.2.1 + F_a * t.2.1 + b0 + F_a * (t'.2.1 + t.2.1))
        have h1 : x.1.1 + F_a * t.1.1 + a0 + F_a * (t'.1.1 + t.1.1) = x.1.1 + a0 + F_a * t'.1.1 := by
          linear_combination (F_a * t.1.1) * Char2Chowla.Part17d.two_eq_zero_poly
        have h2 : x.2.1 + F_a * t.2.1 + b0 + F_a * (t'.2.1 + t.2.1) = x.2.1 + b0 + F_a * t'.2.1 := by
          linear_combination (F_a * t.2.1) * Char2Chowla.Part17d.two_eq_zero_poly
        rw [h1, h2, show x.1.1 + F_a * t.1.1 + a0 = x.1.1 + a0 + F_a * t.1.1 by ring,
          show x.2.1 + F_a * t.2.1 + b0 = x.2.1 + b0 + F_a * t.2.1 by ring]
      rw [hre, Fintype.sum_prod_type]; unfold corrSumHyperBox
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      dsimp only [fb, chiPHyperShift]; rw [Finset.prod_mul_distrib]; rfl
    simp_rw [hswap]; simp
  have havg : (Fintype.card T : ℤ) * Sval = ∑ x : U, fa (x.1.1 + a0) (x.2.1 + b0) *
      ∑ t : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1) := by
    calc (Fintype.card T : ℤ) * Sval = ∑ _t : T, Sval := by simp
      _ = ∑ t : T, ∑ x : U, fa (x.1.1 + a0) (x.2.1 + b0) *
            fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1) :=
          Finset.sum_congr rfl (fun t _ => hS_shift t)
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U) (fun _ => (1 : ℤ))
    (fun x => fa (x.1.1 + a0) (x.2.1 + b0) * ∑ t : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hCS
  have hCS1 : ((Fintype.card T : ℤ) * Sval) ^ 2 ≤
      (Fintype.card U : ℤ) * ((Fintype.card T : ℤ) *
        ∑ δ : T, |corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * δ.1.1) (F_a * δ.2.1)|) := by
    rw [havg]
    refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h1 : (∑ x : U, (fa (x.1.1 + a0) (x.2.1 + b0) *
        ∑ t : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1)) ^ 2) ≤
        ∑ x : U, (∑ t : T, fb (x.1.1 + a0 + F_a * t.1.1) (x.2.1 + b0 + F_a * t.2.1)) ^ 2 :=
      Finset.sum_le_sum (fun x _ => by
        rw [mul_pow]
        have hfa2 : (fa (x.1.1 + a0) (x.2.1 + b0)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [hfa_abs (x.1.1 + a0) (x.2.1 + b0), abs_nonneg (fa (x.1.1 + a0) (x.2.1 + b0))]
        exact (mul_le_mul_of_nonneg_right hfa2 (sq_nonneg _)).trans_eq (one_mul _))
    rw [hexpand] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => le_abs_self _)) (Nat.cast_nonneg _))
  have hcardU : (Fintype.card U : ℤ) = (2 : ℤ) ^ (mA + mB) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2,
      ← pow_add]; push_cast; rfl
  have hcardT : (Fintype.card T : ℤ) = (2 : ℤ) ^ (mA + mB - 2 * d_a) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2,
      ← pow_add]; push_cast; congr 1; omega
  have hTpos : (0 : ℤ) < (Fintype.card T : ℤ) := by rw [hcardT]; positivity
  have hUeq : (Fintype.card U : ℤ) = (2 : ℤ) ^ (2 * d_a) * (Fintype.card T : ℤ) := by
    rw [hcardU, hcardT, ← pow_add]; congr 1; omega
  refine le_of_mul_le_mul_left ?_ (pow_pos hTpos 2)
  calc (Fintype.card T : ℤ) ^ 2 * Sval ^ 2 = ((Fintype.card T : ℤ) * Sval) ^ 2 := by ring
    _ ≤ (Fintype.card U : ℤ) * ((Fintype.card T : ℤ) *
          ∑ δ : T, |corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * δ.1.1) (F_a * δ.2.1)|) := hCS1
    _ = _ := by rw [hUeq]; ring

/-- **Abstract Steps 1–4 Hypercube VdC Engine**: given a box localization
`S = ∑_{x ∈ V_{mA} × V_{mB}} fa(x + x₀) · fb(x + x₀)` with `|fa| ≤ 1` and `F_a`-invariance,
yields `S² ≤ 2 · A_d^{ω_b} · 2^{mA + mB + d_b} + 2 · C_d^{ω_b} · 2^{mA + mB + 2 d_a}`. -/
private theorem hypercube_vdc_box_engine {mA mB d_a : ℕ} {a0 b0 F₁ F_a : (ZMod 2)[X]}
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hF₁ : F₁ ≠ 0) (hmA1 : 1 ≤ mA) (hmBmA : mB ≤ mA) (hmA_le : mA ≤ mB + 1) (hda_mB : d_a ≤ mB)
    (hFa_deg : F_a.natDegree = d_a)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ hypercubeBadPoly V)))
    (hcop_Fa : ∀ P ∈ S_b, IsCoprime F_a P)
    (hdb_ge : mA ≤ (∏ P ∈ S_b, P).natDegree) (hdb_le : (∏ P ∈ S_b, P).natDegree ≤ mA + mB)
    (Sval : ℤ) (fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hfa_abs : ∀ A B, |fa A B| ≤ 1)
    (hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B)
    (hS_box : Sval = ∑ x : Polynomial.degreeLT (ZMod 2) mA × Polynomial.degreeLT (ZMod 2) mB,
      fa (x.1.1 + a0) (x.2.1 + b0) *
      ∏ P ∈ S_b, chiPHyper F₁ δ₁ V' P (x.1.1 + a0) (x.2.1 + b0)) :
    let d := Module.finrank (ZMod 2) V
    let d_b := (∏ P ∈ S_b, P).natDegree
    (Sval : ℝ) ^ 2 ≤
      2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB + d_b) +
      2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB + 2 * d_a) := by
  intro d d_b
  set T := Polynomial.degreeLT (ZMod 2) (mA - d_a) × Polynomial.degreeLT (ZMod 2) (mB - d_a)
  have hCS_Z := hypercube_vdc_cauchy_schwarz_box V' hmBmA hda_mB hFa_deg S_b Sval fa hfa_abs hfa_inv hS_box
  set Δ := mA + mB - d_b
  let degB : T → ℕ := fun t => ∑ P ∈ badSetHyper S_b V (F_a * t.1.1) (F_a * t.2.1), P.natDegree
  have hSb_prime : ∀ P ∈ S_b, Prime P := fun P hP =>
    Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hP)).1
  have hdeg_ge : ∀ P ∈ S_b, d ≤ P.natDegree := fun P hP =>
    good_prime_deg_ge_d P (Char2Chowla.Part17a.monic_of_ne_zero (hSb_prime P hP).ne_zero)
      (hSb_prime P hP).irreducible V (Finset.mem_filter.mp (hSb hP)).2
  obtain ⟨hsum_le, hsum_gt⟩ := hyper_step4_sums (α := mA - d_a) (β := mB - d_a) (Δ := Δ)
    (by omega) (by omega) V S_b hSb_prime hcop_Fa hdeg_ge
  have hsplit_T : (∑ t : T, (|corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * t.1.1) (F_a * t.2.1)| : ℝ)) ≤
      ((2 : ℝ) ^ (d + 2)) ^ S_b.card * (2 : ℝ) ^ d_b *
        (∑ t ∈ (Finset.univ : Finset T).filter (fun t => degB t ≤ Δ), (2 : ℝ) ^ (degB t)) +
      (2 : ℝ) ^ (mA + mB) * (((Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset T) (fun t => degB t ≤ Δ)]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun t _ => by
        exact_mod_cast abs_corrSumHyperBox_le_wd hV'le hδ₁V hδ₁not hsplit hF₁ hmA1 hmBmA S_b hSb hdb_ge
          (a0 := a0) (b0 := b0) (sh₁ := F_a * t.1.1) (sh₂ := F_a * t.2.1))
    · calc _ ≤ ∑ _t ∈ (Finset.univ : Finset T).filter (fun t => ¬ (degB t ≤ Δ)), (2 : ℝ) ^ (mA + mB) :=
            Finset.sum_le_sum (fun t _ => by exact_mod_cast abs_corrSumHyperBox_le_pow mA mB a0 b0 F₁ δ₁ V' S_b _ _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdbΔ : (2 : ℝ) ^ d_b * (2 : ℝ) ^ Δ = (2 : ℝ) ^ (mA + mB) := by rw [← pow_add]; congr 1; omega
  have hmΔ : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ (-(Δ : ℝ)) = (2 : ℝ) ^ d_b := by
    have hΔr : (Δ : ℝ) = ((mA + mB : ℕ) : ℝ) - (d_b : ℝ) := Nat.cast_sub hdb_le
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((mA + mB : ℕ) : ℝ) + -(Δ : ℝ) = (d_b : ℝ) by linarith, Real.rpow_natCast]
  have hAeq : ((2 : ℝ) ^ (d + 2)) ^ S_b.card * (2 : ℝ) ^ S_b.card = (hyperA d : ℝ) ^ S_b.card := by
    rw [← mul_pow]; congr 1; unfold hyperA; push_cast; rw [← pow_succ]
  have hCeq : ((2 : ℝ) ^ (d + 2)) ^ S_b.card * (1 + (2 : ℝ) ^ d) ^ S_b.card = (hyperC d : ℝ) ^ S_b.card := by
    rw [← mul_pow]; congr 1; unfold hyperC; push_cast; rfl
  have h2_le_A : (2 : ℝ) ^ S_b.card ≤ (hyperA d : ℝ) ^ S_b.card := by
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    unfold hyperA; exact_mod_cast (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ d + 3)))
  have h12_le_C : (1 + (2 : ℝ) ^ d) ^ S_b.card ≤ (hyperC d : ℝ) ^ S_b.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    unfold hyperC; push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by exact_mod_cast Nat.one_le_pow (d + 2) 2 (by decide)
    nlinarith [show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ d by positivity]
  have hcomb : (∑ t : T, (|corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * t.1.1) (F_a * t.2.1)| : ℝ)) ≤
      2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a)) +
      2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB) := by
    have h1 := hsplit_T.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      (mul_le_mul_of_nonneg_left hsum_gt (by positivity)))
    have ht1 : ((2 : ℝ) ^ (d + 2)) ^ S_b.card * (2 : ℝ) ^ d_b *
        ((2 : ℝ) ^ (mA - d_a + (mB - d_a)) * (2 : ℝ) ^ S_b.card + (1 + (2 : ℝ) ^ d) ^ S_b.card * (2 : ℝ) ^ Δ) =
        (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a)) +
        (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB) := by
      calc _ = (((2 : ℝ) ^ (d + 2)) ^ S_b.card * (2 : ℝ) ^ S_b.card) * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a)) +
            (((2 : ℝ) ^ (d + 2)) ^ S_b.card * (1 + (2 : ℝ) ^ d) ^ S_b.card) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ Δ) := by ring
        _ = _ := by rw [hAeq, hCeq, hdbΔ]
    have ht2 : (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ (mA - d_a + (mB - d_a)) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card +
        (1 + (2 : ℝ) ^ d) ^ S_b.card) ≤
        (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a)) +
        (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB) := by
      have ha : (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ (mA - d_a + (mB - d_a)) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card) =
          (2 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a)) := by
        calc _ = (2 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ (-(Δ : ℝ))) * (2 : ℝ) ^ (mA - d_a + (mB - d_a)) := by ring
          _ = _ := by rw [hmΔ]
      rw [mul_add, ha]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_A (by positivity)) (by positivity))
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h12_le_C (by positivity))
    linarith
  have hCS_R : (Sval : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * d_a) *
      ∑ t : T, (|corrSumHyperBox mA mB a0 b0 F₁ δ₁ V' S_b (F_a * t.1.1) (F_a * t.2.1)| : ℝ) := by
    exact_mod_cast hCS_Z
  calc (Sval : ℝ) ^ 2
      ≤ (2 : ℝ) ^ (2 * d_a) * (2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a)) +
          2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB)) :=
        hCS_R.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
    _ = 2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB + d_b) +
        2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (mA + mB + 2 * d_a) := by
        have hp1 : (2 : ℝ) ^ (2 * d_a) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a))) =
            (2 : ℝ) ^ (mA + mB + d_b) := by rw [← pow_add, ← pow_add]; congr 1; omega
        have hp2 : (2 : ℝ) ^ (2 * d_a) * (2 : ℝ) ^ (mA + mB) = (2 : ℝ) ^ (mA + mB + 2 * d_a) := by
          rw [← pow_add]; congr 1; omega
        calc _ = 2 * (hyperA d : ℝ) ^ S_b.card * ((2 : ℝ) ^ (2 * d_a) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ (mA - d_a + (mB - d_a)))) +
                2 * (hyperC d : ℝ) ^ S_b.card * ((2 : ℝ) ^ (2 * d_a) * (2 : ℝ) ^ (mA + mB)) := by ring
          _ = _ := by rw [hp1, hp2]

end GeneralHypercubeVdC

/-! ## §3. Proposition `prop:vdc-hyper` (i) Even Degree and (ii) Odd Degree -/

section PropVdCHyper

open scoped Classical

private lemma chiHcanHyper_shift_eq {F₁ δ₁ A B M t₁ t₂ : (ZMod 2)[X]}
    (V' : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V']
    (hHM : Char2Chowla.Part17a.sqfullPart F₁ ∣ M) :
    chiHcanHyper F₁ δ₁ V' (A + M * t₁) (B + M * t₂) = chiHcanHyper F₁ δ₁ V' A B := by
  unfold chiHcanHyper
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  set H := Char2Chowla.Part17a.sqfullPart F₁
  set Aν := A + Char2Chowla.Part5.split0 ν
  set Bν := B + Char2Chowla.Part5.split1 ν
  have hAeq : A + M * t₁ + Char2Chowla.Part5.split0 ν = Aν + M * t₁ := by dsimp only [Aν]; ring
  have hBeq : B + M * t₂ + Char2Chowla.Part5.split1 ν = Bν + M * t₂ := by dsimp only [Bν]; ring
  rw [hAeq, hBeq]
  have hA : H ^ 1 ∣ (Aν + M * t₁) - Aν := by
    rw [pow_one, show Aν + M * t₁ - Aν = M * t₁ by ring]; exact dvd_mul_of_dvd_left hHM _
  have hB : H ^ 1 ∣ (Bν + M * t₂) - Bν := by
    rw [pow_one, show Bν + M * t₂ - Bν = M * t₂ by ring]; exact dvd_mul_of_dvd_left hHM _
  set G := Aν ^ 2 + Polynomial.X * Bν ^ 2
  set G' := (Aν + M * t₁) ^ 2 + Polynomial.X * (Bν + M * t₂) ^ 2
  have hGG' : H ^ 2 ∣ G' - G :=
    (Char2Chowla.Part2.double_frobenius_congruence_lift H (Aν + M * t₁) Aν (Bν + M * t₂) Bν 1 hA hB).1
  have hGG'' : H ^ 2 ∣ (G' + δ₁) - (G + δ₁) := by simpa [show (G' + δ₁) - (G + δ₁) = G' - G by ring] using hGG'
  have hc1 : IsCoprime G' H ↔ IsCoprime G H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG')
  have hc2 : IsCoprime (G' + δ₁) H ↔ IsCoprime (G + δ₁) H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG'')
  unfold Char2Chowla.Part17f.chiHcan; dsimp only
  by_cases h : IsCoprime G' H ∧ IsCoprime (G' + δ₁) H
  · have h' : IsCoprime G H ∧ IsCoprime (G + δ₁) H := ⟨hc1.mp h.1, hc2.mp h.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    refine congrArg Char2Chowla.Part2.signZ2 ?_
    have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.1.pow_right (n := 2)) ?_
      have e : G' * (Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G) =
          (G' * Char2Chowla.Part17f.invHsq H G' - 1) - (G * Char2Chowla.Part17f.invHsq H G - 1) -
            (G' - G) * Char2Chowla.Part17f.invHsq H G := by ring
      rw [e]; exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.1)
        (Char2Chowla.Part17f.invHsq_spec h'.1)) (dvd_mul_of_dvd_left hGG' _)
    have hW2 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (G' + δ₁) - Char2Chowla.Part17f.invHsq H (G + δ₁) := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.2.pow_right (n := 2)) ?_
      have e : (G' + δ₁) * (Char2Chowla.Part17f.invHsq H (G' + δ₁) - Char2Chowla.Part17f.invHsq H (G + δ₁)) =
          ((G' + δ₁) * Char2Chowla.Part17f.invHsq H (G' + δ₁) - 1) -
            ((G + δ₁) * Char2Chowla.Part17f.invHsq H (G + δ₁) - 1) -
            ((G' + δ₁) - (G + δ₁)) * Char2Chowla.Part17f.invHsq H (G + δ₁) := by ring
      rw [e]; exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.2)
        (Char2Chowla.Part17f.invHsq_spec h'.2)) (dvd_mul_of_dvd_left hGG'' _)
    rw [Char2Chowla.Part17c.phiH_congr hGG' hW1, Char2Chowla.Part17c.phiH_congr hGG'' hW2]
  · have h' : ¬ (IsCoprime G H ∧ IsCoprime (G + δ₁) H) := fun ⟨h1, h2⟩ => h ⟨hc1.mpr h1, hc2.mpr h2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

private lemma chiPHyper_shift_eq {F₁ δ₁ P A B M t₁ t₂ : (ZMod 2)[X]}
    (V' : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V']
    (hPmon : P.Monic) (hPM : P ∣ M) :
    chiPHyper F₁ δ₁ V' P (A + M * t₁) (B + M * t₂) = chiPHyper F₁ δ₁ V' P A B := by
  rw [chiPHyper_modByMonic F₁ δ₁ V' P (A + M * t₁) (B + M * t₂), chiPHyper_modByMonic F₁ δ₁ V' P A B]
  have h1 : (A + M * t₁) %ₘ P = A %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon (by
      rw [show A + M * t₁ - A = M * t₁ by ring]; exact dvd_mul_of_dvd_left hPM _)
  have h2 : (B + M * t₂) %ₘ P = B %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon (by
      rw [show B + M * t₂ - B = M * t₂ by ring]; exact dvd_mul_of_dvd_left hPM _)
  rw [h1, h2]

/-- **Proposition `prop:vdc-hyper(i)` (squared form, even degree `n = 2m`)**:
`S_V(F₁; m)² ≤ 2 · A_d^{ω_b} · 2^{2m - k - d_a} + 2 · C_d^{ω_b} · 2^{m + 2 d_a}`. -/
theorem prop_vdc_hyper_even_sq {m : ℕ} {F₁ : (ZMod 2)[X]}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 1 ≤ m) (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmH : m + hypercubeMaxDeg V ≤ 2 * F₁.natDegree)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ hypercubeBadPoly V)))
    (hdb_ge : (m + 1) / 2 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d := Module.finrank (ZMod 2) V
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := F₁.natDegree - d_b
    let k := m - F₁.natDegree
    (evenHypercubeFibreSum m V F₁ : ℝ) ^ 2 ≤
      2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - k - d_a) +
      2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) := by
  intro d d_b d_a k
  obtain ⟨δ₁, V', hδ₁V, _, hV'le, hδ₁not, hsplit⟩ := exists_hypercube_split V hd
  have _ : FiniteDimensional (ZMod 2) V' :=
    FiniteDimensional.of_injective (Submodule.inclusion hV'le) (Submodule.inclusion_injective hV'le)
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)
  set F_a := (∏ P ∈ S' \ S_b, P) * Char2Chowla.Part17a.sqfullPart F₁
  have hSb' : S_b ⊆ S' := fun P hP => (Finset.mem_filter.mp (hSb hP)).1
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero
  obtain ⟨_, _, _, hdeg_add, hcop_Fa⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props hF₁ S_b hSb'
  have hFa_deg : F_a.natDegree = d_a := by dsimp only [d_a, d_b, F_a, S'] at *; omega
  let fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    chiHcanHyper F₁ δ₁ V' A B * ∏ P ∈ S' \ S_b, chiPHyper F₁ δ₁ V' P A B
  have hfa_abs : ∀ A B, |fa A B| ≤ 1 := fun A B => by
    dsimp only [fa]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (abs_chiHcanHyper_le_one F₁ δ₁ V' A B)
      ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => abs_chiPHyper_le_one F₁ δ₁ V' P A B)).trans_eq Finset.prod_const_one)
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by decide)).trans_eq (one_mul 1)
  have hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B := fun A B t₁ t₂ => by
    dsimp only [fa]
    rw [chiHcanHyper_shift_eq V' (dvd_mul_left (Char2Chowla.Part17a.sqfullPart F₁) _)]
    exact congrArg (chiHcanHyper F₁ δ₁ V' A B * ·) (Finset.prod_congr rfl (fun P hP => chiPHyper_shift_eq V'
      (hS'mon P (Finset.mem_sdiff.mp hP).1) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun Q => Q) hP) _)))
  have hS_box : evenHypercubeFibreSum m V F₁ =
      ∑ x : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) × Polynomial.degreeLT (ZMod 2) (m / 2),
        fa (x.1.1 + Char2Chowla.Part17d.aShift m) (x.2.1 + Char2Chowla.Part17d.bShift m) *
        ∏ P ∈ S_b, chiPHyper F₁ δ₁ V' P (x.1.1 + Char2Chowla.Part17d.aShift m)
          (x.2.1 + Char2Chowla.Part17d.bShift m) := by
    unfold evenHypercubeFibreSum
    refine Fintype.sum_equiv (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm) _ _ (fun F₀ => ?_)
    rw [even_hypercube_box_factorization hV'le hδ₁V hδ₁not hsplit hF₁ hd1 hdm hmH F₀]
    have hA : (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm F₀).1.1 + Char2Chowla.Part17d.aShift m =
        Char2Chowla.Part5.split0 F₀.1 := by
      change Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part17d.aShift m + Char2Chowla.Part17d.aShift m = _
      rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    have hB : (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm F₀).2.1 + Char2Chowla.Part17d.bShift m =
        Char2Chowla.Part5.split1 F₀.1 := by
      change Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part17d.bShift m + Char2Chowla.Part17d.bShift m = _
      rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [hA, hB]; dsimp only [fa]; rw [mul_assoc, ← Finset.prod_sdiff hSb']
  have heng := hypercube_vdc_box_engine hV'le hδ₁V hδ₁not hsplit hF₁ (by omega) (by omega) (by omega)
    (by dsimp only [d_a, d_b] at *; omega) hFa_deg S_b hSb hcop_Fa hdb_ge
    (by omega) (evenHypercubeFibreSum m V F₁) fa hfa_abs hfa_inv hS_box
  have he1 : (m + 1) / 2 + m / 2 + (∏ P ∈ S_b, P).natDegree = 2 * m - k - d_a := by
    dsimp only [k, d_a]; omega
  have he2 : (m + 1) / 2 + m / 2 + 2 * d_a = m + 2 * d_a := by omega
  simpa only [he1, he2] using heng

/-- **Proposition `prop:vdc-hyper(i)` (square-root form, even degree `n = 2m`)**:
`|S_V(F₁; m)| ≤ 2 · C_d^{ω_b/2} · 2^m · (2^{-(k + d_a)/2} + 2^{-(m - 2 d_a)/2})`. -/
theorem prop_vdc_hyper_even {m : ℕ} {F₁ : (ZMod 2)[X]}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 1 ≤ m) (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmH : m + hypercubeMaxDeg V ≤ 2 * F₁.natDegree)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ hypercubeBadPoly V)))
    (hdb_ge : (m + 1) / 2 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d := Module.finrank (ZMod 2) V
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := F₁.natDegree - d_b
    let k := m - F₁.natDegree
    |(evenHypercubeFibreSum m V F₁ : ℝ)| ≤
      2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
        ((2 : ℝ) ^ (-(((k + d_a : ℕ) : ℝ) / 2)) + (2 : ℝ) ^ (-(((m - 2 * d_a : ℕ) : ℝ) / 2))) := by
  intro d d_b d_a k
  have hsq := prop_vdc_hyper_even_sq V hd hm hF₁ hd1 hdm hmH S_b hSb hdb_ge
  have hAC : (hyperA d : ℝ) ^ S_b.card ≤ (hyperC d : ℝ) ^ S_b.card :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hyperA_lt_hyperC hd).le) _
  obtain ⟨_, _, _, hdeg_add, _⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props hF₁ S_b
    (fun P hP => (Finset.mem_filter.mp (hSb hP)).1)
  have h2da_le : 2 * d_a ≤ m := by dsimp only [d_a, d_b] at *; omega
  have hkd_le : k + d_a ≤ 2 * m := by dsimp only [k, d_a] at *; omega
  set R1 : ℝ := (2 : ℝ) ^ (-(((k + d_a : ℕ) : ℝ) / 2))
  set R2 : ℝ := (2 : ℝ) ^ (-(((m - 2 * d_a : ℕ) : ℝ) / 2))
  have hR1sq : ((2 : ℝ) ^ m * R1) ^ 2 = (2 : ℝ) ^ (2 * m - k - d_a) := by
    dsimp only [R1]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 (m * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    have hcast : ((2 * m - k - d_a : ℕ) : ℝ) = 2 * (m : ℝ) - ((k + d_a : ℕ) : ℝ) := by
      rw [show 2 * m - k - d_a = 2 * m - (k + d_a) by omega, Nat.cast_sub hkd_le]; push_cast; ring
    rw [hcast]; push_cast; ring
  have hR2sq : ((2 : ℝ) ^ m * R2) ^ 2 = (2 : ℝ) ^ (m + 2 * d_a) := by
    dsimp only [R2]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 (m * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    have hcast : ((m - 2 * d_a : ℕ) : ℝ) = (m : ℝ) - 2 * (d_a : ℝ) := by
      rw [Nat.cast_sub h2da_le]; push_cast; ring
    rw [hcast]; push_cast; ring
  have hCsq : ((hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 = (hyperC d : ℝ) ^ S_b.card := by
    rw [← Real.rpow_natCast ((hyperC d : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((S_b.card : ℝ) / 2) * (2 : ℕ) = (S_b.card : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hsq_le : (evenHypercubeFibreSum m V F₁ : ℝ) ^ 2 ≤
      (2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m * (R1 + R2)) ^ 2 := by
    have hstep1 : 2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - k - d_a) +
        2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) ≤
        4 * (hyperC d : ℝ) ^ S_b.card * (((2 : ℝ) ^ m * R1) ^ 2 + ((2 : ℝ) ^ m * R2) ^ 2) := by
      rw [hR1sq, hR2sq]
      have hA := mul_le_mul_of_nonneg_right hAC (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m - k - d_a))
      nlinarith [show (0 : ℝ) ≤ (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - k - d_a) by positivity,
        show (0 : ℝ) ≤ (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) by positivity]
    have hcross : ((2 : ℝ) ^ m * R1) ^ 2 + ((2 : ℝ) ^ m * R2) ^ 2 ≤
        ((2 : ℝ) ^ m * R1 + (2 : ℝ) ^ m * R2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ m * R1) * ((2 : ℝ) ^ m * R2) by positivity]
    calc _ ≤ 4 * (hyperC d : ℝ) ^ S_b.card * (((2 : ℝ) ^ m * R1) ^ 2 + ((2 : ℝ) ^ m * R2) ^ 2) := hsq.trans hstep1
      _ ≤ 4 * (hyperC d : ℝ) ^ S_b.card * ((2 : ℝ) ^ m * R1 + (2 : ℝ) ^ m * R2) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m * (R1 + R2)) ^ 2 := by
          calc _ = 4 * ((hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ m * (R1 + R2)) ^ 2 := by
                rw [hCsq]; ring
            _ = _ := by ring
  nlinarith [sq_abs (evenHypercubeFibreSum m V F₁ : ℝ), abs_nonneg (evenHypercubeFibreSum m V F₁ : ℝ),
    show (0 : ℝ) ≤ 2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m * (R1 + R2) by positivity]

/-- **Proposition `prop:vdc-hyper(ii)` (squared form, odd degree `n = 2m + 1`)**:
`S_V^{odd}(F₁; m)² ≤ 2 · A_d^{ω_b} · 2^{2m + 1 - d_a} + 2 · C_d^{ω_b} · 2^{m + 1 + 2 d_a}`. -/
theorem prop_vdc_hyper_odd_sq {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hHm : hypercubeMaxDeg V ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ hypercubeBadPoly V)))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d := Module.finrank (ZMod 2) V
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := m - d_b
    (oddHypercubeFibreSum m V F₁.1 : ℝ) ^ 2 ≤
      2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) +
      2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) := by
  intro d d_b d_a
  obtain ⟨δ₁, V', hδ₁V, _, hV'le, hδ₁not, hsplit⟩ := exists_hypercube_split V hd
  have _ : FiniteDimensional (ZMod 2) V' :=
    FiniteDimensional.of_injective (Submodule.inclusion hV'le) (Submodule.inclusion_injective hV'le)
  have hF₁ : F₁.1 ≠ 0 := F₁.2.1.ne_zero
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)
  set F_a := (∏ P ∈ S' \ S_b, P) * Char2Chowla.Part17a.sqfullPart F₁.1
  have hSb' : S_b ⊆ S' := fun P hP => (Finset.mem_filter.mp (hSb hP)).1
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero
  obtain ⟨_, _, _, hdeg_add, hcop_Fa⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props hF₁ S_b hSb'
  have hFa_deg : F_a.natDegree = d_a := by dsimp only [d_a, d_b, F_a, S'] at *; rw [F₁.2.2] at hdeg_add; omega
  let fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    chiHcanHyper F₁.1 δ₁ V' A B * ∏ P ∈ S' \ S_b, chiPHyper F₁.1 δ₁ V' P A B
  have hfa_abs : ∀ A B, |fa A B| ≤ 1 := fun A B => by
    dsimp only [fa]; rw [abs_mul, Finset.abs_prod]
    exact (mul_le_mul (abs_chiHcanHyper_le_one F₁.1 δ₁ V' A B)
      ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => abs_chiPHyper_le_one F₁.1 δ₁ V' P A B)).trans_eq Finset.prod_const_one)
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by decide)).trans_eq (one_mul 1)
  have hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B := fun A B t₁ t₂ => by
    dsimp only [fa]
    rw [chiHcanHyper_shift_eq V' (dvd_mul_left (Char2Chowla.Part17a.sqfullPart F₁.1) _)]
    exact congrArg (chiHcanHyper F₁.1 δ₁ V' A B * ·) (Finset.prod_congr rfl (fun P hP => chiPHyper_shift_eq V'
      (hS'mon P (Finset.mem_sdiff.mp hP).1) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun Q => Q) hP) _)))
  have hS_box : oddHypercubeFibreSum m V F₁.1 =
      ∑ x : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2),
        fa (x.1.1 + 0) (x.2.1 + 0) *
        ∏ P ∈ S_b, chiPHyper F₁.1 δ₁ V' P (x.1.1 + 0) (x.2.1 + 0) := by
    unfold oddHypercubeFibreSum
    refine Fintype.sum_equiv (Char2Chowla.Part20a1.oddBoxEquiv m) _ _ (fun F₀ => ?_)
    rw [odd_hypercube_box_factorization hV'le hδ₁V hδ₁not hsplit hm F₁ hHm F₀]
    simp only [add_zero]
    have hA : (Char2Chowla.Part20a1.oddBoxEquiv m F₀).1.1 = Char2Chowla.Part5.split0 F₀.1 := rfl
    have hB : (Char2Chowla.Part20a1.oddBoxEquiv m F₀).2.1 = Char2Chowla.Part5.split1 F₀.1 := rfl
    rw [hA, hB]; dsimp only [fa]; rw [mul_assoc, ← Finset.prod_sdiff hSb']
  have heng := hypercube_vdc_box_engine hV'le hδ₁V hδ₁not hsplit hF₁ (by omega) (by omega) (by omega)
    (by dsimp only [d_a, d_b] at *; rw [F₁.2.2] at hdeg_add; omega) hFa_deg S_b hSb hcop_Fa hdb_ge
    (by rw [F₁.2.2] at hdeg_add; omega) (oddHypercubeFibreSum m V F₁.1) fa hfa_abs hfa_inv hS_box
  have he1 : m / 2 + 1 + (m + 1) / 2 + (∏ P ∈ S_b, P).natDegree = 2 * m + 1 - d_a := by
    dsimp only [d_a]; rw [F₁.2.2] at hdeg_add; omega
  have he2 : m / 2 + 1 + (m + 1) / 2 + 2 * d_a = m + 1 + 2 * d_a := by omega
  simpa only [he1, he2] using heng

/-- **Proposition `prop:vdc-hyper(ii)` (square-root form, odd degree `n = 2m + 1`)**:
`|S_V^{odd}(F₁; m)| ≤ 2 · C_d^{ω_b/2} · 2^{m+1} · (2^{-(d_a + 1)/2} + 2^{-(m + 1 - 2 d_a)/2})`. -/
theorem prop_vdc_hyper_odd {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hHm : hypercubeMaxDeg V ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ hypercubeBadPoly V)))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d := Module.finrank (ZMod 2) V
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := m - d_b
    |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
        ((2 : ℝ) ^ (-(((d_a + 1 : ℕ) : ℝ) / 2)) + (2 : ℝ) ^ (-(((m + 1 - 2 * d_a : ℕ) : ℝ) / 2))) := by
  intro d d_b d_a
  have hsq := prop_vdc_hyper_odd_sq V hd hm F₁ hHm S_b hSb hdb_ge
  have hAC : (hyperA d : ℝ) ^ S_b.card ≤ (hyperC d : ℝ) ^ S_b.card :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hyperA_lt_hyperC hd).le) _
  obtain ⟨_, _, _, hdeg_add, _⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props F₁.2.1.ne_zero S_b
    (fun P hP => (Finset.mem_filter.mp (hSb hP)).1)
  have h2da_le : 2 * d_a ≤ m + 1 := by dsimp only [d_a, d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  have hda1_le : d_a + 1 ≤ 2 * (m + 1) := by dsimp only [d_a, d_b] at *; omega
  set R1 : ℝ := (2 : ℝ) ^ (-(((d_a + 1 : ℕ) : ℝ) / 2))
  set R2 : ℝ := (2 : ℝ) ^ (-(((m + 1 - 2 * d_a : ℕ) : ℝ) / 2))
  have hR1sq : ((2 : ℝ) ^ (m + 1) * R1) ^ 2 = (2 : ℝ) ^ (2 * m + 1 - d_a) := by
    dsimp only [R1]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 ((m + 1) * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    have hcast : ((2 * m + 1 - d_a : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) - ((d_a + 1 : ℕ) : ℝ) := by
      rw [show 2 * m + 1 - d_a = 2 * (m + 1) - (d_a + 1) by omega, Nat.cast_sub hda1_le]; push_cast; ring
    rw [hcast]; push_cast; ring
  have hR2sq : ((2 : ℝ) ^ (m + 1) * R2) ^ 2 = (2 : ℝ) ^ (m + 1 + 2 * d_a) := by
    dsimp only [R2]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 ((m + 1) * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    have hcast : ((m + 1 - 2 * d_a : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 2 * (d_a : ℝ) := by
      rw [Nat.cast_sub h2da_le]; push_cast; ring
    rw [hcast]; push_cast; ring
  have hCsq : ((hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 = (hyperC d : ℝ) ^ S_b.card := by
    rw [← Real.rpow_natCast ((hyperC d : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((S_b.card : ℝ) / 2) * (2 : ℕ) = (S_b.card : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hsq_le : (oddHypercubeFibreSum m V F₁.1 : ℝ) ^ 2 ≤
      (2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
    have hstep1 : 2 * (hyperA d : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) +
        2 * (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) ≤
        4 * (hyperC d : ℝ) ^ S_b.card * (((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2) := by
      rw [hR1sq, hR2sq]
      have hA := mul_le_mul_of_nonneg_right hAC (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1 - d_a))
      nlinarith [show (0 : ℝ) ≤ (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) by positivity,
        show (0 : ℝ) ≤ (hyperC d : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) by positivity]
    have hcross : ((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2 ≤
        ((2 : ℝ) ^ (m + 1) * R1 + (2 : ℝ) ^ (m + 1) * R2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1) * R1) * ((2 : ℝ) ^ (m + 1) * R2) by positivity]
    calc _ ≤ 4 * (hyperC d : ℝ) ^ S_b.card * (((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2) := hsq.trans hstep1
      _ ≤ 4 * (hyperC d : ℝ) ^ S_b.card * ((2 : ℝ) ^ (m + 1) * R1 + (2 : ℝ) ^ (m + 1) * R2) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
          calc _ = 4 * ((hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
                rw [hCsq]; ring
            _ = _ := by ring
  nlinarith [sq_abs (oddHypercubeFibreSum m V F₁.1 : ℝ), abs_nonneg (oddHypercubeFibreSum m V F₁.1 : ℝ),
    show (0 : ℝ) ≤ 2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2) by positivity]

end PropVdCHyper

end Char2Chowla.Part22b1
