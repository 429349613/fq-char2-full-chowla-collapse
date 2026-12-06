/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part21a1RestrictedBoxAndCompletion

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 21a2: `T`-Restricted Bad-Shift Counting & Fibre van der Corput Bounds (`prop:vdc-restricted`)

This module completes `prop:vdc-restricted` (i) and (ii) over `(ZMod 2)[X]`:
* `card_resBadShift_fiber_le`: unified bad-shift counting for `α ≤ β ≤ α + 1`;
* `proposition_even_restricted_vdc_sq` and `proposition_even_restricted_vdc`;
* `proposition_odd_restricted_vdc_sq` and `proposition_odd_restricted_vdc`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part21a2

open Polynomial Finset
open scoped Classical

/-! ## §3. Unified Bad-Shift Counting, Step-4 Assembly, and `prop:vdc-restricted` (i)–(ii) -/

section RestrictedVdCMain

/-- **Unified `T`-restricted bad-shift counting**:
for `α ≤ β ≤ α + 1` and `Q ⊆ S_b` coprime to `F_a` and `X`,
`N_T(Q) ≤ 2^{|Q|} · (2^{α + β} · 2^{-2 δ_Q} + 1)`. -/
theorem card_resBadShift_fiber_le {α β : ℕ} (hαβ : α ≤ β) (hβα : β ≤ α + 1)
    {F_a h₀ : (ZMod 2)[X]} (S_b Q : Finset (ZMod 2)[X])
    (hQprime : ∀ P ∈ Q, Prime P) (hQcop : ∀ P ∈ Q, IsCoprime F_a P)
    (hQcopX : ∀ P ∈ Q, IsCoprime Polynomial.X P) :
    let TT := Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β
    let δQ := ∑ P ∈ Q, P.natDegree
    (((Finset.univ : Finset TT).filter
        (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1)
          (F_a * t.2.1))).card : ℝ) ≤
      (2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) := by
  intro TT δQ
  set MQ := ∏ P ∈ Q, P
  have hQmon : ∀ P ∈ Q, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hQprime P hP).ne_zero
  have hMQ_mon : MQ.Monic := Polynomial.monic_prod_of_monic Q _ hQmon
  have hMQ_deg : MQ.natDegree = δQ := Polynomial.natDegree_prod_of_monic Q _ hQmon
  let fib : Finset (ZMod 2)[X] → Finset TT := fun A =>
    Finset.univ.filter (fun t =>
      (∀ P ∈ A, P ∣ F_a * Polynomial.X * t.1.1 ∧ P ∣ F_a * t.2.1) ∧
      (∀ P ∈ Q \ A, P ∣ F_a * Polynomial.X * t.1.1 + Char2Chowla.Part5.split0 h₀ ∧
        P ∣ F_a * t.2.1 + Char2Chowla.Part5.split1 h₀))
  have hcover : (Finset.univ : Finset TT).filter
      (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)) ⊆
      Q.powerset.biUnion fib := by
    intro t ht
    have hQt := (Finset.mem_filter.mp ht).2
    refine Finset.mem_biUnion.mpr ⟨Q.filter (fun P => P ∣ F_a * Polynomial.X * t.1.1 ∧ P ∣ F_a * t.2.1),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro P hP; exact (Finset.mem_filter.mp hP).2
    · intro P hP
      obtain ⟨hPQ, hnotA⟩ := Finset.mem_sdiff.mp hP
      exact (Finset.mem_filter.mp (hQt hPQ)).2.resolve_left (fun h => hnotA (Finset.mem_filter.mpr ⟨hPQ, h⟩))
  have hfib_card : ∀ A ∈ Q.powerset,
      ((fib A).card : ℝ) ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1 := by
    intro A _
    by_cases hne : (fib A).Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have hdvd_diff : ∀ t ∈ fib A, MQ ∣ (t.1.1 + t0.1.1) ∧ MQ ∣ (t.2.1 + t0.2.1) := by
        intro t ht
        have ht' := (Finset.mem_filter.mp ht).2; have ht0' := (Finset.mem_filter.mp ht0).2
        have hP_dvd : ∀ P ∈ Q, P ∣ (t.1.1 + t0.1.1) ∧ P ∣ (t.2.1 + t0.2.1) := by
          intro P hP
          have hmul_dvd : P ∣ (F_a * Polynomial.X) * (t.1.1 + t0.1.1) ∧ P ∣ F_a * (t.2.1 + t0.2.1) := by
            by_cases hPA : P ∈ A
            · exact ⟨by rw [mul_add]; exact dvd_add (ht'.1 P hPA).1 (ht0'.1 P hPA).1,
                by rw [mul_add]; exact dvd_add (ht'.1 P hPA).2 (ht0'.1 P hPA).2⟩
            · have hPs : P ∈ Q \ A := Finset.mem_sdiff.mpr ⟨hP, hPA⟩
              have h1 : (F_a * Polynomial.X) * (t.1.1 + t0.1.1) =
                  (F_a * Polynomial.X * t.1.1 + Char2Chowla.Part5.split0 h₀) +
                    (F_a * Polynomial.X * t0.1.1 + Char2Chowla.Part5.split0 h₀) := by
                linear_combination -(Char2Chowla.Part5.split0 h₀) * Char2Chowla.Part17d.two_eq_zero_poly
              have h2 : F_a * (t.2.1 + t0.2.1) =
                  (F_a * t.2.1 + Char2Chowla.Part5.split1 h₀) +
                    (F_a * t0.2.1 + Char2Chowla.Part5.split1 h₀) := by
                linear_combination -(Char2Chowla.Part5.split1 h₀) * Char2Chowla.Part17d.two_eq_zero_poly
              exact ⟨by rw [h1]; exact dvd_add (ht'.2 P hPs).1 (ht0'.2 P hPs).1,
                by rw [h2]; exact dvd_add (ht'.2 P hPs).2 (ht0'.2 P hPs).2⟩
          have hcopFX : IsCoprime (F_a * Polynomial.X) P := (hQcop P hP).mul_left (hQcopX P hP)
          exact ⟨hcopFX.symm.dvd_of_dvd_mul_left hmul_dvd.1,
            (hQcop P hP).symm.dvd_of_dvd_mul_left hmul_dvd.2⟩
        exact ⟨(Char2Chowla.Part17a.prod_primes_dvd_iff Q hQprime _).mpr (fun P hP => (hP_dvd P hP).1),
          (Char2Chowla.Part17a.prod_primes_dvd_iff Q hQprime _).mpr (fun P hP => (hP_dvd P hP).2)⟩
      by_cases hle : δQ ≤ α
      · set W := Polynomial.degreeLT (ZMod 2) (α - δQ) × Polynomial.degreeLT (ZMod 2) (β - δQ)
        let g : TT → W := fun t =>
          (⟨(t.1.1 + t0.1.1) /ₘ MQ, by
            rw [← hMQ_deg]; exact Char2Chowla.Part17g.divByMonic_mem_degreeLT hMQ_mon
              (by rw [hMQ_deg]; omega) _ (add_mem t.1.2 t0.1.2)⟩,
           ⟨(t.2.1 + t0.2.1) /ₘ MQ, by
            rw [← hMQ_deg]; exact Char2Chowla.Part17g.divByMonic_mem_degreeLT hMQ_mon
              (by rw [hMQ_deg]; omega) _ (add_mem t.2.2 t0.2.2)⟩)
        have hinj : ((fib A : Set TT)).InjOn g := by
          intro t1 ht1 t2 ht2 hEq
          have h1 := congrArg (fun p : W => p.1.1) hEq
          have h2 := congrArg (fun p : W => p.2.1) hEq
          dsimp only [g] at h1 h2
          have hd1 := hdvd_diff t1 (Finset.mem_coe.mp ht1); have hd2 := hdvd_diff t2 (Finset.mem_coe.mp ht2)
          have hmul : ∀ p : (ZMod 2)[X], MQ ∣ p → p = MQ * (p /ₘ MQ) := fun p hp => by
            have := Polynomial.modByMonic_add_div p MQ
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hMQ_mon).mpr hp, zero_add] at this; exact this.symm
          exact Prod.ext
            (Subtype.ext (add_right_cancel (by rw [hmul _ hd1.1, hmul _ hd2.1, h1])))
            (Subtype.ext (add_right_cancel (by rw [hmul _ hd1.2, hmul _ hd2.2, h2])))
        have hcard : (fib A).card ≤ 2 ^ (α + β - 2 * δQ) := by
          calc (fib A).card ≤ (Finset.univ : Finset W).card :=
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
        calc ((fib A).card : ℝ) ≤ ((2 ^ (α + β - 2 * δQ) : ℕ) : ℝ) := by exact_mod_cast hcard
          _ = (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) := hpow_eq
          _ ≤ _ := by linarith
      · have hsub : fib A ⊆ {t0} := by
          intro t ht
          have hd := hdvd_diff t ht
          have h1 : t.1.1 + t0.1.1 = 0 := Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hMQ_mon
            (Char2Chowla.Part17g.mem_degreeLT_mono (add_mem t.1.2 t0.1.2) (by rw [hMQ_deg]; omega)) hd.1
          have h2 : t.2.1 + t0.2.1 = 0 := Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hMQ_mon
            (Char2Chowla.Part17g.mem_degreeLT_mono (add_mem t.2.2 t0.2.2) (by rw [hMQ_deg]; omega)) hd.2
          rw [Finset.mem_singleton]
          exact Prod.ext (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h1))
            (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h2))
        have hc1 : ((fib A).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton t0)
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  calc (((Finset.univ : Finset TT).filter
          (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1))).card : ℝ)
      ≤ ((Q.powerset.biUnion fib).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ A ∈ Q.powerset, ((fib A).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ Q.powerset, ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) :=
        Finset.sum_le_sum hfib_card
    _ = (2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * (δQ : ℝ))) + 1) := by
        simp [Finset.card_powerset]; ring

private lemma powerset_sums_le (S_b : Finset (ZMod 2)[X]) (hdeg : ∀ P ∈ S_b, 1 ≤ P.natDegree) :
    (∑ Q ∈ S_b.powerset, (2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ S_b.card ∧
    (∑ Q ∈ S_b.powerset, (2 : ℝ) ^ Q.card) = (3 : ℝ) ^ S_b.card := by
  constructor
  · have heq : (∑ Q ∈ S_b.powerset,
        (2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) =
        ∏ P ∈ S_b, ((2 : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℝ)) + 1) := by
      rw [Finset.prod_add (s := S_b) (f := fun P => (2 : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℝ)))
        (g := fun _ => (1 : ℝ))]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]; congr 1
      have hpr : ∀ U : Finset (ZMod 2)[X],
          (2 : ℝ) ^ (-((∑ P ∈ U, P.natDegree : ℕ) : ℝ)) = ∏ x ∈ U, (2 : ℝ) ^ (-(x.natDegree : ℝ)) := by
        intro U; induction U using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add, neg_add,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), ih]
      exact hpr Q
    rw [heq]
    calc ∏ P ∈ S_b, ((2 : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℝ)) + 1)
        ≤ ∏ _P ∈ S_b, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => by
          have h1 : (2 : ℝ) ^ (-(P.natDegree : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hdeg P hP
              linarith)
          rw [Real.rpow_neg_one] at h1; linarith)
      _ = (2 : ℝ) ^ S_b.card := Finset.prod_const _
  · have h3 : (∏ _P ∈ S_b, ((2 : ℝ) + 1)) = (3 : ℝ) ^ S_b.card := by
      rw [show (2 : ℝ) + 1 = 3 by norm_num, Finset.prod_const]
    rw [← h3, Finset.prod_add (s := S_b) (f := fun _ => (2 : ℝ)) (g := fun _ => (1 : ℝ))]
    refine Finset.sum_congr rfl (fun Q _ => by simp)

private lemma res_step4_deg_le_delta_sum {α β Δ : ℕ} (hαβ : α ≤ β) (hβα : β ≤ α + 1)
    {F_a h₀ : (ZMod 2)[X]} (S_b : Finset (ZMod 2)[X])
    (hSb_prime : ∀ P ∈ S_b, Prime P) (hcop : ∀ P ∈ S_b, IsCoprime F_a P)
    (hcopX : ∀ P ∈ S_b, IsCoprime Polynomial.X P) :
    let TT := Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β
    let degB : TT → ℕ := fun t =>
      ∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1), P.natDegree
    (∑ t ∈ (Finset.univ : Finset TT).filter (fun t => degB t ≤ Δ), (2 : ℝ) ^ (degB t)) ≤
      (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card * (2 : ℝ) ^ Δ := by
  intro TT degB
  have hpow := powerset_sums_le S_b (fun P hP => Irreducible.natDegree_pos (hSb_prime P hP).irreducible)
  let NQ : Finset (ZMod 2)[X] → ℝ := fun Q =>
    (((Finset.univ : Finset TT).filter
      (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1))).card : ℝ)
  have hpt : ∀ t ∈ (Finset.univ : Finset TT).filter (fun t => degB t ≤ Δ),
      (2 : ℝ) ^ (degB t) ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
        if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
        then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0 := by
    intro t ht
    set Γ := Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
    have hΓm : Γ ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp ht).2⟩
    exact (Finset.single_le_sum (f := fun Q => if Q ⊆ Γ then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0)
      (fun Q _ => by split_ifs <;> positivity) hΓm).trans_eq' (by simp [degB, Γ])
  calc _ ≤ ∑ t ∈ (Finset.univ : Finset TT).filter (fun t => degB t ≤ Δ),
          ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
            if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
            then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0 := Finset.sum_le_sum hpt
    _ ≤ ∑ t : TT, ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
          if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
          then (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    _ = ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
          (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * NQ Q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun Q _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm])
    _ ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ∑ P ∈ Q, P.natDegree ≤ Δ),
          ((2 : ℝ) ^ (α + β) * ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Δ * (2 : ℝ) ^ Q.card) := by
        refine Finset.sum_le_sum (fun Q hQ => ?_)
        have hQs := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
        have hNQ := card_resBadShift_fiber_le (h₀ := h₀) hαβ hβα S_b Q
          (fun P hP => hSb_prime P (hQs hP)) (fun P hP => hcop P (hQs hP)) (fun P hP => hcopX P (hQs hP))
        refine (mul_le_mul_of_nonneg_left hNQ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree))).trans ?_
        rw [mul_add, mul_one, mul_add]
        have hr : (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) =
            (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have h2 : (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) *
            ((2 : ℝ) ^ Q.card * ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))))) =
            (2 : ℝ) ^ (α + β) * ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) := by
          calc _ = (2 : ℝ) ^ (α + β) * ((2 : ℝ) ^ Q.card *
                  ((2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))))) := by ring
            _ = _ := by rw [hr]
        have h3 : (2 : ℝ) ^ (∑ P ∈ Q, P.natDegree) * (2 : ℝ) ^ Q.card ≤ (2 : ℝ) ^ Δ * (2 : ℝ) ^ Q.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hQ).2) (by positivity)
        linarith
    _ ≤ ∑ Q ∈ S_b.powerset,
          ((2 : ℝ) ^ (α + β) * ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Δ * (2 : ℝ) ^ Q.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card * (2 : ℝ) ^ Δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpow.2]
        linarith [mul_le_mul_of_nonneg_left hpow.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (α + β))]

private lemma res_step4_deg_gt_delta_sum {α β Δ : ℕ} (hαβ : α ≤ β) (hβα : β ≤ α + 1)
    {F_a h₀ : (ZMod 2)[X]} (S_b : Finset (ZMod 2)[X])
    (hSb_prime : ∀ P ∈ S_b, Prime P) (hcop : ∀ P ∈ S_b, IsCoprime F_a P)
    (hcopX : ∀ P ∈ S_b, IsCoprime Polynomial.X P) :
    let TT := Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β
    let degB : TT → ℕ := fun t =>
      ∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1), P.natDegree
    (((Finset.univ : Finset TT).filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ) ≤
      (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card := by
  intro TT degB
  have hpow := powerset_sums_le S_b (fun P hP => Irreducible.natDegree_pos (hSb_prime P hP).irreducible)
  let NQ : Finset (ZMod 2)[X] → ℝ := fun Q =>
    (((Finset.univ : Finset TT).filter
      (fun t => Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1))).card : ℝ)
  have hpt : ∀ t ∈ (Finset.univ : Finset TT).filter (fun t => ¬ (degB t ≤ Δ)),
      (1 : ℝ) ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
        if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
        then (1 : ℝ) else 0 := by
    intro t ht
    set Γ := Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
    have hΓm : Γ ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp ht).2⟩
    exact (Finset.single_le_sum (f := fun Q => if Q ⊆ Γ then (1 : ℝ) else 0)
      (fun Q _ => by split_ifs <;> positivity) hΓm).trans_eq' (by simp [Γ])
  calc (((Finset.univ : Finset TT).filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ)
      = ∑ _t ∈ (Finset.univ : Finset TT).filter (fun t => ¬ (degB t ≤ Δ)), (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ (Finset.univ : Finset TT).filter (fun t => ¬ (degB t ≤ Δ)),
          ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
            if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
            then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
    _ ≤ ∑ t : TT, ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
          if Q ⊆ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)
          then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    _ = ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)), NQ Q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun Q _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one])
    _ ≤ ∑ Q ∈ S_b.powerset.filter (fun Q => ¬ (∑ P ∈ Q, P.natDegree ≤ Δ)),
          ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) *
              ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Q.card) := by
        refine Finset.sum_le_sum (fun Q hQ => ?_)
        have hQs := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
        have hQgt : Δ < ∑ P ∈ Q, P.natDegree := Nat.lt_of_not_le (Finset.mem_filter.mp hQ).2
        refine (card_resBadShift_fiber_le hαβ hβα S_b Q (fun P hP => hSb_prime P (hQs hP))
          (fun P hP => hcop P (hQs hP)) (fun P hP => hcopX P (hQs hP))).trans ?_
        rw [mul_add, mul_one]
        have h2 : (2 : ℝ) ^ (-(2 * ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) ≤
            (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : (Δ : ℝ) ≤ ((∑ P ∈ Q, P.natDegree : ℕ) : ℝ) := by exact_mod_cast hQgt.le
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Q.card * (2 : ℝ) ^ (α + β))
        linarith
    _ ≤ ∑ Q ∈ S_b.powerset,
          ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) *
              ((2 : ℝ) ^ Q.card * (2 : ℝ) ^ (-((∑ P ∈ Q, P.natDegree : ℕ) : ℝ))) +
            (2 : ℝ) ^ Q.card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpow.2]
        linarith [mul_le_mul_of_nonneg_left hpow.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)))]

/-- Unified Step-4 combination for `T`-restricted correlation sums. -/
private lemma res_vdc_step4_combine {nA nB d_a : ℕ} {A₀ B₀ F₁ h₀ F_a : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hXnot : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P))
    (hcop : ∀ P ∈ S_b, IsCoprime F_a P)
    (hdaA : d_a ≤ nA) (hnAB : nA ≤ nB) (hnBA : nB ≤ nA + 1)
    (hFb_deg1 : 1 ≤ (∏ P ∈ S_b, P).natDegree)
    (hnA_db : nA ≤ (∏ P ∈ S_b, P).natDegree) (hnB_db : nB ≤ (∏ P ∈ S_b, P).natDegree)
    (hdb_le : (∏ P ∈ S_b, P).natDegree ≤ nA + nB) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    (2 : ℝ) ^ (2 * d_a) *
      (∑ t₁ : Polynomial.degreeLT (ZMod 2) (nA - d_a),
        ∑ t₂ : Polynomial.degreeLT (ZMod 2) (nB - d_a),
          (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t₁.1) (F_a * t₂.1)| : ℝ)) ≤
      2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB + d_b) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB + 2 * d_a) := by
  intro d_b
  set α := nA - d_a
  set β := nB - d_a
  set Δ := nA + nB - d_b
  set TT := Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β
  have hαβ : α ≤ β := by omega
  have hβα : β ≤ α + 1 := by omega
  have hSb_prime : ∀ P ∈ S_b, Prime P := fun P hP =>
    Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hP)).1
  have hcopX : ∀ P ∈ S_b, IsCoprime Polynomial.X P := fun P hP =>
    Polynomial.irreducible_X.coprime_iff_not_dvd.mpr (hXnot P hP)
  let degB : TT → ℕ := fun t =>
    ∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ (F_a * Polynomial.X * t.1.1) (F_a * t.2.1), P.natDegree
  have hsplit_T : (∑ t : TT, (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)| : ℝ)) ≤
      (8 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b *
        (∑ t ∈ (Finset.univ : Finset TT).filter (fun t => degB t ≤ Δ), (2 : ℝ) ^ (degB t)) +
      (2 : ℝ) ^ (nA + nB) * (((Finset.univ : Finset TT).filter (fun t => ¬ (degB t ≤ Δ))).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset TT) (fun t => degB t ≤ Δ)]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun t _ => by
        exact_mod_cast Char2Chowla.Part21a1.abs_resCorrSum_le_w8 hF₁ S_b hSb hXnot hFb_deg1 hnA_db hnB_db
          (A₀ := A₀) (B₀ := B₀) (δ₁ := F_a * Polynomial.X * t.1.1) (δ₂ := F_a * t.2.1))
    · calc _ ≤ ∑ _t ∈ (Finset.univ : Finset TT).filter (fun t => ¬ (degB t ≤ Δ)), (2 : ℝ) ^ (nA + nB) :=
            Finset.sum_le_sum (fun t _ => by exact_mod_cast Char2Chowla.Part21a1.abs_resCorrSum_le_pow nA nB A₀ B₀ F₁ h₀ S_b _ _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_le := res_step4_deg_le_delta_sum (h₀ := h₀) (Δ := Δ) hαβ hβα S_b hSb_prime hcop hcopX
  have hsum_gt := res_step4_deg_gt_delta_sum (h₀ := h₀) (Δ := Δ) hαβ hβα S_b hSb_prime hcop hcopX
  have hdbΔ : (2 : ℝ) ^ d_b * (2 : ℝ) ^ Δ = (2 : ℝ) ^ (nA + nB) := by rw [← pow_add]; congr 1; omega
  have hmΔ : (2 : ℝ) ^ (nA + nB) * (2 : ℝ) ^ (-(Δ : ℝ)) = (2 : ℝ) ^ d_b := by
    have hΔr : (Δ : ℝ) = ((nA + nB : ℕ) : ℝ) - (d_b : ℝ) := Nat.cast_sub hdb_le
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((nA + nB : ℕ) : ℝ) + -(Δ : ℝ) = (d_b : ℝ) by linarith, Real.rpow_natCast]
  have h8_2 : (8 : ℝ) ^ S_b.card * (2 : ℝ) ^ S_b.card = (16 : ℝ) ^ S_b.card := by rw [← mul_pow]; norm_num
  have h8_3 : (8 : ℝ) ^ S_b.card * (3 : ℝ) ^ S_b.card = (24 : ℝ) ^ S_b.card := by rw [← mul_pow]; norm_num
  have h2_le_16 : (2 : ℝ) ^ S_b.card ≤ (16 : ℝ) ^ S_b.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3_le_24 : (3 : ℝ) ^ S_b.card ≤ (24 : ℝ) ^ S_b.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcomb : (∑ t : TT, (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)| : ℝ)) ≤
      2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB) := by
    have h1 := hsplit_T.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      (mul_le_mul_of_nonneg_left hsum_gt (by positivity)))
    have hterm1 : (8 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b *
        ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card * (2 : ℝ) ^ Δ) =
        (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β) +
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB) := by
      calc _ = ((8 : ℝ) ^ S_b.card * (2 : ℝ) ^ S_b.card) * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β) +
              ((8 : ℝ) ^ S_b.card * (3 : ℝ) ^ S_b.card) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ Δ) := by ring
        _ = _ := by rw [h8_2, h8_3, hdbΔ]
    have hterm2 : (2 : ℝ) ^ (nA + nB) *
        ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card + (3 : ℝ) ^ S_b.card) ≤
        (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β) +
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB) := by
      have ha : (2 : ℝ) ^ (nA + nB) * ((2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(Δ : ℝ)) * (2 : ℝ) ^ S_b.card) =
          (2 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β) := by
        calc _ = (2 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (nA + nB) * (2 : ℝ) ^ (-(Δ : ℝ))) * (2 : ℝ) ^ (α + β) := by ring
          _ = _ := by rw [hmΔ]
      rw [mul_add, ha]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_16 (by positivity)) (by positivity))
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3_le_24 (by positivity))
    linarith
  have hsum_eq : (∑ t₁ : Polynomial.degreeLT (ZMod 2) (nA - d_a),
      ∑ t₂ : Polynomial.degreeLT (ZMod 2) (nB - d_a),
        (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t₁.1) (F_a * t₂.1)| : ℝ)) =
      ∑ t : TT, (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)| : ℝ) :=
    (Fintype.sum_prod_type (fun t : TT => (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)| : ℝ))).symm
  rw [hsum_eq]
  calc (2 : ℝ) ^ (2 * d_a) *
        (∑ t : TT, (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t.1.1) (F_a * t.2.1)| : ℝ))
      ≤ (2 : ℝ) ^ (2 * d_a) *
          (2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β) +
            2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = 2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB + d_b) +
          2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (nA + nB + 2 * d_a) := by
        have hp1 : (2 : ℝ) ^ (2 * d_a) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β)) =
            (2 : ℝ) ^ (nA + nB + d_b) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hp2 : (2 : ℝ) ^ (2 * d_a) * (2 : ℝ) ^ (nA + nB) = (2 : ℝ) ^ (nA + nB + 2 * d_a) := by
          rw [← pow_add]; congr 1; omega
        calc _ = 2 * (16 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (2 * d_a) * ((2 : ℝ) ^ d_b * (2 : ℝ) ^ (α + β))) +
                2 * (24 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (2 * d_a) * (2 : ℝ) ^ (nA + nB)) := by ring
          _ = _ := by rw [hp1, hp2]

/-- **`T`-restricted even-degree fibre van der Corput bound (squared form, `prop:vdc-restricted` (i))**:
`|S_{even, a₀}(F₁; m)|² ≤ 2 · 16^{ω_b} · 2^{2m - 1 - k - d_a} + 2 · 24^{ω_b} · 2^{m - 1 + 2 d_a}`. -/
theorem proposition_even_restricted_vdc_sq (a₀ : ZMod 2) {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hXnot : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P))
    (hdb_ge : (m + 1) / 2 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := F₁.natDegree - d_b
    let k := m - F₁.natDegree
    ((Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ : ℝ) ^ 2) ≤
      2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - 1 - k - d_a) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m - 1 + 2 * d_a) := by
  intro d_b d_a k
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)
  set F_a := (∏ P ∈ S' \ S_b, P) * Char2Chowla.Part17a.sqfullPart F₁
  have hSb' : S_b ⊆ S' := fun P hP => (Finset.mem_filter.mp (hSb hP)).1
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero
  obtain ⟨_, _, _, hdeg_add, hcop_Fa⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props hF₁ S_b hSb'
  have hFa_deg : F_a.natDegree = d_a := by dsimp only [d_a, d_b, F_a, S'] at *; omega
  set nA := (m + 1) / 2 - 1
  set nB := m / 2
  set A₀ := Char2Chowla.Part17d.aShift m + Polynomial.C a₀
  set B₀ := Char2Chowla.Part17d.bShift m
  let fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    Char2Chowla.Part17f.chiHcan F₁ h₀ A B * ∏ P ∈ S' \ S_b, Char2Chowla.Part17c.chiP F₁ h₀ P A B
  let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁ h₀ P A B
  have hfa_abs : ∀ A B, |fa A B| ≤ 1 := fun A B => by
    dsimp only [fa]; rw [abs_mul, Finset.abs_prod]
    have h1 : |Char2Chowla.Part17f.chiHcan F₁ h₀ A B| ≤ 1 := by
      unfold Char2Chowla.Part17f.chiHcan; dsimp only; split_ifs <;> simp [Char2Chowla.Part2.abs_signZ2]
    have h2 : (∏ P ∈ S' \ S_b, |Char2Chowla.Part17c.chiP F₁ h₀ P A B|) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => Char2Chowla.Part17c.abs_chiP_le_one F₁ h₀ P A B)).trans_eq Finset.prod_const_one
    exact (mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by decide)).trans_eq (one_mul 1)
  have hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B := fun A B t₁ t₂ => by
    dsimp only [fa]
    rw [Char2Chowla.Part21a1.chiHcan_shift_eq (dvd_mul_left (Char2Chowla.Part17a.sqfullPart F₁) _)]
    congr 1
    exact Finset.prod_congr rfl (fun P hP => Char2Chowla.Part21a1.chiP_shift_eq (hS'mon P (Finset.mem_sdiff.mp hP).1)
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun Q => Q) hP) _))
  have hS_box : Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ =
      ∑ x : Polynomial.degreeLT (ZMod 2) nA × Polynomial.degreeLT (ZMod 2) nB,
        fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) * fb (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) := by
    rw [Char2Chowla.Part21a1.evenResFibreSum_eq_subtype]
    refine Fintype.sum_equiv (Char2Chowla.Part21a1.evenResBoxEquiv a₀ m hm) _ _ (fun F₀ => ?_)
    rw [Char2Chowla.Part18c.box_factorization_canonical hF₁ hd1 hdm hmh F₀.1]
    obtain ⟨hA, hB⟩ := Char2Chowla.Part21a1.evenResBoxEquiv_split0_split1 a₀ hm F₀
    rw [hA, hB]; dsimp only [fa, fb, A₀, B₀]; rw [mul_assoc, ← Finset.prod_sdiff hSb']
  have hCS_Z := Char2Chowla.Part21a1.res_vdc_cauchy_schwarz_core (nA := nA) (nB := nB) (A₀ := A₀) (B₀ := B₀)
    (F₁ := F₁) (h₀ := h₀) S_b hFa_deg (by omega) (by omega) fa hfa_abs hfa_inv
  dsimp only at hCS_Z; rw [← hS_box] at hCS_Z
  have hCS : ((Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * d_a) *
      ∑ t₁ : Polynomial.degreeLT (ZMod 2) (nA - d_a),
        ∑ t₂ : Polynomial.degreeLT (ZMod 2) (nB - d_a),
          (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t₁.1) (F_a * t₂.1)| : ℝ) := by
    exact_mod_cast hCS_Z
  have hstep4 := res_vdc_step4_combine (nA := nA) (nB := nB) (d_a := d_a) (A₀ := A₀) (B₀ := B₀)
    (h₀ := h₀) hF₁ S_b hSb hXnot hcop_Fa (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  refine (hCS.trans hstep4).trans_eq ?_
  have he1 : nA + nB + d_b = 2 * m - 1 - k - d_a := by dsimp only [nA, nB, k, d_a, d_b] at *; omega
  have he2 : nA + nB + 2 * d_a = m - 1 + 2 * d_a := by dsimp only [nA, nB] at *; omega
  rw [he1, he2]

/-- **`T`-restricted even-degree fibre van der Corput bound (square-root form)**:
`|S_{even, a₀}(F₁; m)| ≤ 2 · 24^{ω_b/2} · 2^m · (2^{-(k + d_a)/2} + 2^{-(m - 2 d_a)/2})`. -/
theorem proposition_even_restricted_vdc (a₀ : ZMod 2) {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hXnot : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P))
    (hdb_ge : (m + 1) / 2 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := F₁.natDegree - d_b
    let k := m - F₁.natDegree
    |(Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ : ℝ)| ≤
      2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
        ((2 : ℝ) ^ (-(((k + d_a : ℕ) : ℝ) / 2)) + (2 : ℝ) ^ (-(((m - 2 * d_a : ℕ) : ℝ) / 2))) := by
  intro d_b d_a k
  have hsq := proposition_even_restricted_vdc_sq a₀ hm hF₁ hd1 hdm hmh S_b hSb hXnot hdb_ge
  obtain ⟨_, _, _, hdeg_add, _⟩ :=
    Char2Chowla.Part19b1.split_Fa_Fb_props hF₁ S_b (fun P hP => (Finset.mem_filter.mp (hSb hP)).1)
  have h16_le_24 : (16 : ℝ) ^ S_b.card ≤ (24 : ℝ) ^ S_b.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2da_le : 2 * d_a ≤ m := by dsimp only [d_a, d_b] at *; omega
  have hkda_le : k + d_a ≤ 2 * m := by dsimp only [k, d_a, d_b] at *; omega
  set R1 : ℝ := (2 : ℝ) ^ (-(((k + d_a : ℕ) : ℝ) / 2))
  set R2 : ℝ := (2 : ℝ) ^ (-(((m - 2 * d_a : ℕ) : ℝ) / 2))
  have hR1sq : ((2 : ℝ) ^ m * R1) ^ 2 = (2 : ℝ) ^ (2 * m - k - d_a) := by
    dsimp only [R1]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 (m * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    rw [show 2 * m - k - d_a = 2 * m - (k + d_a) by omega, Nat.cast_sub hkda_le]; push_cast; ring
  have hR2sq : ((2 : ℝ) ^ m * R2) ^ 2 = (2 : ℝ) ^ (m + 2 * d_a) := by
    dsimp only [R2]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 (m * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub h2da_le]; push_cast; ring
  have h24sq : ((24 : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 = (24 : ℝ) ^ S_b.card := by
    rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
      show ((S_b.card : ℝ) / 2) * (2 : ℕ) = (S_b.card : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hp1 : (2 : ℝ) ^ (2 * m - 1 - k - d_a) ≤ (2 : ℝ) ^ (2 * m - k - d_a) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : (2 : ℝ) ^ (m - 1 + 2 * d_a) ≤ (2 : ℝ) ^ (m + 2 * d_a) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq_le : ((Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ : ℝ) ^ 2) ≤
      (2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m * (R1 + R2)) ^ 2 := by
    have hstep1 : 2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - 1 - k - d_a) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m - 1 + 2 * d_a) ≤
        4 * (24 : ℝ) ^ S_b.card * (((2 : ℝ) ^ m * R1) ^ 2 + ((2 : ℝ) ^ m * R2) ^ 2) := by
      rw [hR1sq, hR2sq]
      have hA : (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - 1 - k - d_a) ≤
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - k - d_a) :=
        mul_le_mul h16_le_24 hp1 (by positivity) (by positivity)
      have hB : (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m - 1 + 2 * d_a) ≤
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - k - d_a) by positivity,
        show (0 : ℝ) ≤ (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) by positivity]
    have hcross : ((2 : ℝ) ^ m * R1) ^ 2 + ((2 : ℝ) ^ m * R2) ^ 2 ≤
        ((2 : ℝ) ^ m * R1 + (2 : ℝ) ^ m * R2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ m * R1) * ((2 : ℝ) ^ m * R2) by positivity]
    calc ((Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ : ℝ) ^ 2)
        ≤ 4 * (24 : ℝ) ^ S_b.card * (((2 : ℝ) ^ m * R1) ^ 2 + ((2 : ℝ) ^ m * R2) ^ 2) := hsq.trans hstep1
      _ ≤ 4 * (24 : ℝ) ^ S_b.card * ((2 : ℝ) ^ m * R1 + (2 : ℝ) ^ m * R2) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m * (R1 + R2)) ^ 2 := by
          calc _ = 4 * ((24 : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ m * (R1 + R2)) ^ 2 := by
                rw [h24sq]; ring
            _ = _ := by ring
  have hrhs_nn : 0 ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m * (R1 + R2) := by positivity
  nlinarith [sq_abs (Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ : ℝ), abs_nonneg (Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁ : ℝ)]

/-- **`T`-restricted odd-degree fibre van der Corput bound (squared form, `prop:vdc-restricted` (ii))**:
`|S_{odd, a₀}(F₁; m)|² ≤ 2 · 16^{ω_b} · 2^{2m - d_a} + 2 · 24^{ω_b} · 2^{m + 2 d_a}`. -/
theorem proposition_odd_restricted_vdc_sq (a₀ : ZMod 2) {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hXnot : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := m - d_b
    ((Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ) ^ 2) ≤
      2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - d_a) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) := by
  intro d_b d_a
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)
  set F_a := (∏ P ∈ S' \ S_b, P) * Char2Chowla.Part17a.sqfullPart F₁.1
  have hSb' : S_b ⊆ S' := fun P hP => (Finset.mem_filter.mp (hSb hP)).1
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero
  obtain ⟨_, _, _, hdeg_add, hcop_Fa⟩ := Char2Chowla.Part19b1.split_Fa_Fb_props F₁.2.1.ne_zero S_b hSb'
  have hFa_deg : F_a.natDegree = d_a := by dsimp only [d_a, d_b, F_a, S'] at *; rw [F₁.2.2] at hdeg_add; omega
  set nA := m / 2
  set nB := (m + 1) / 2
  set A₀ := Polynomial.C a₀
  set B₀ : (ZMod 2)[X] := 0
  let fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    Char2Chowla.Part17f.chiHcan F₁.1 h₀ A B * ∏ P ∈ S' \ S_b, Char2Chowla.Part17c.chiP F₁.1 h₀ P A B
  let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁.1 h₀ P A B
  have hfa_abs : ∀ A B, |fa A B| ≤ 1 := fun A B => by
    dsimp only [fa]; rw [abs_mul, Finset.abs_prod]
    have h1 : |Char2Chowla.Part17f.chiHcan F₁.1 h₀ A B| ≤ 1 := by
      unfold Char2Chowla.Part17f.chiHcan; dsimp only; split_ifs <;> simp [Char2Chowla.Part2.abs_signZ2]
    have h2 : (∏ P ∈ S' \ S_b, |Char2Chowla.Part17c.chiP F₁.1 h₀ P A B|) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => Char2Chowla.Part17c.abs_chiP_le_one F₁.1 h₀ P A B)).trans_eq Finset.prod_const_one
    exact (mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by decide)).trans_eq (one_mul 1)
  have hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B := fun A B t₁ t₂ => by
    dsimp only [fa]
    rw [Char2Chowla.Part21a1.chiHcan_shift_eq (dvd_mul_left (Char2Chowla.Part17a.sqfullPart F₁.1) _)]
    congr 1
    exact Finset.prod_congr rfl (fun P hP => Char2Chowla.Part21a1.chiP_shift_eq (hS'mon P (Finset.mem_sdiff.mp hP).1)
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun Q => Q) hP) _))
  have hS_box : Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 =
      ∑ x : Polynomial.degreeLT (ZMod 2) nA × Polynomial.degreeLT (ZMod 2) nB,
        fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) * fb (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) := by
    rw [Char2Chowla.Part21a1.oddResFibreSum_eq_subtype]
    refine Fintype.sum_equiv (Char2Chowla.Part21a1.oddResBoxEquiv a₀ m) _ _ (fun F₀ => ?_)
    rw [Char2Chowla.Part20a1.odd_box_factorization_canonical hm F₁ hh₀ F₀.1]
    obtain ⟨hA, hB⟩ := Char2Chowla.Part21a1.oddResBoxEquiv_split0_split1 a₀ m F₀
    rw [hA, hB]; dsimp only [fa, fb, A₀, B₀]; rw [mul_assoc, ← Finset.prod_sdiff hSb']
  have hCS_Z := Char2Chowla.Part21a1.res_vdc_cauchy_schwarz_core (nA := nA) (nB := nB) (A₀ := A₀) (B₀ := B₀)
    (F₁ := F₁.1) (h₀ := h₀) S_b hFa_deg (by omega) (by omega) fa hfa_abs hfa_inv
  dsimp only at hCS_Z; rw [← hS_box] at hCS_Z
  have hCS : ((Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * d_a) *
      ∑ t₁ : Polynomial.degreeLT (ZMod 2) (nA - d_a),
        ∑ t₂ : Polynomial.degreeLT (ZMod 2) (nB - d_a),
          (|Char2Chowla.Part21a1.resCorrSum nA nB A₀ B₀ F₁.1 h₀ S_b (F_a * Polynomial.X * t₁.1) (F_a * t₂.1)| : ℝ) := by
    exact_mod_cast hCS_Z
  have hdb_le_m : d_b ≤ m := by dsimp only [d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  have hstep4 := res_vdc_step4_combine (nA := nA) (nB := nB) (d_a := d_a) (A₀ := A₀) (B₀ := B₀)
    (h₀ := h₀) F₁.2.1.ne_zero S_b hSb hXnot hcop_Fa (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  refine (hCS.trans hstep4).trans_eq ?_
  have he1 : nA + nB + d_b = 2 * m - d_a := by dsimp only [nA, nB, d_a, d_b] at *; omega
  have he2 : nA + nB + 2 * d_a = m + 2 * d_a := by dsimp only [nA, nB] at *; omega
  rw [he1, he2]

/-- **`T`-restricted odd-degree fibre van der Corput bound (square-root form)**:
`|S_{odd, a₀}(F₁; m)| ≤ 2 · 24^{ω_b/2} · 2^{m + 1} · (2^{-(d_a + 1)/2} + 2^{-(m + 1 - 2 d_a)/2})`. -/
theorem proposition_odd_restricted_vdc (a₀ : ZMod 2) {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hXnot : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := m - d_b
    |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
      2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
        ((2 : ℝ) ^ (-(((d_a + 1 : ℕ) : ℝ) / 2)) + (2 : ℝ) ^ (-(((m + 1 - 2 * d_a : ℕ) : ℝ) / 2))) := by
  intro d_b d_a
  have hsq := proposition_odd_restricted_vdc_sq a₀ hm F₁ hh₀ S_b hSb hXnot hdb_ge
  obtain ⟨_, _, _, hdeg_add, _⟩ :=
    Char2Chowla.Part19b1.split_Fa_Fb_props F₁.2.1.ne_zero S_b (fun P hP => (Finset.mem_filter.mp (hSb hP)).1)
  have h16_le_24 : (16 : ℝ) ^ S_b.card ≤ (24 : ℝ) ^ S_b.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2da_le : 2 * d_a ≤ m + 1 := by dsimp only [d_a, d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  have hda1_le : d_a + 1 ≤ 2 * (m + 1) := by dsimp only [d_a, d_b] at *; rw [F₁.2.2] at hdeg_add; omega
  set R1 : ℝ := (2 : ℝ) ^ (-(((d_a + 1 : ℕ) : ℝ) / 2))
  set R2 : ℝ := (2 : ℝ) ^ (-(((m + 1 - 2 * d_a : ℕ) : ℝ) / 2))
  have hR1sq : ((2 : ℝ) ^ (m + 1) * R1) ^ 2 = (2 : ℝ) ^ (2 * m + 1 - d_a) := by
    dsimp only [R1]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 ((m + 1) * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    rw [show 2 * m + 1 - d_a = 2 * (m + 1) - (d_a + 1) by omega, Nat.cast_sub hda1_le]; push_cast; ring
  have hR2sq : ((2 : ℝ) ^ (m + 1) * R2) ^ 2 = (2 : ℝ) ^ (m + 1 + 2 * d_a) := by
    dsimp only [R2]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 ((m + 1) * 2), ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub h2da_le]; push_cast; ring
  have h24sq : ((24 : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 = (24 : ℝ) ^ S_b.card := by
    rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
      show ((S_b.card : ℝ) / 2) * (2 : ℕ) = (S_b.card : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hp1 : (2 : ℝ) ^ (2 * m - d_a) ≤ (2 : ℝ) ^ (2 * m + 1 - d_a) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : (2 : ℝ) ^ (m + 2 * d_a) ≤ (2 : ℝ) ^ (m + 1 + 2 * d_a) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq_le : ((Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ) ^ 2) ≤
      (2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
    have hstep1 : 2 * (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - d_a) +
        2 * (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) ≤
        4 * (24 : ℝ) ^ S_b.card * (((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2) := by
      rw [hR1sq, hR2sq]
      have hA : (16 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m - d_a) ≤
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) :=
        mul_le_mul h16_le_24 hp1 (by positivity) (by positivity)
      have hB : (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 2 * d_a) ≤
          (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) :=
        mul_le_mul_of_nonneg_left hp2 (by positivity)
      nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (2 * m + 1 - d_a) by positivity,
        show (0 : ℝ) ≤ (24 : ℝ) ^ S_b.card * (2 : ℝ) ^ (m + 1 + 2 * d_a) by positivity]
    have hcross : ((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2 ≤
        ((2 : ℝ) ^ (m + 1) * R1 + (2 : ℝ) ^ (m + 1) * R2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1) * R1) * ((2 : ℝ) ^ (m + 1) * R2) by positivity]
    calc ((Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ) ^ 2)
        ≤ 4 * (24 : ℝ) ^ S_b.card * (((2 : ℝ) ^ (m + 1) * R1) ^ 2 + ((2 : ℝ) ^ (m + 1) * R2) ^ 2) := hsq.trans hstep1
      _ ≤ 4 * (24 : ℝ) ^ S_b.card * ((2 : ℝ) ^ (m + 1) * R1 + (2 : ℝ) ^ (m + 1) * R2) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
          calc _ = 4 * ((24 : ℝ) ^ ((S_b.card : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ (m + 1) * (R1 + R2)) ^ 2 := by
                rw [h24sq]; ring
            _ = _ := by ring
  have hrhs_nn : 0 ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) * (R1 + R2) := by positivity
  nlinarith [sq_abs (Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ), abs_nonneg (Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)]

end RestrictedVdCMain

end Char2Chowla.Part21a2
