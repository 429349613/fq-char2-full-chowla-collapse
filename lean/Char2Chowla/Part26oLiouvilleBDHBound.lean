/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26nLiouvilleBDH

/-! # Barban–Davenport–Halberstam variance bound for the Liouville function -/

namespace Char2Chowla.Part26

open Polynomial Finset
open Char2Chowla.Part16 (MonicDeg)
open Char2Chowla.Part5 (card_monic_deg_zmod2)
open Char2Chowla.Part25c3 (monicDivisorCount)
open Char2Chowla.Part25d1 (gowersNormPow)
open scoped Classical

local notation "A₂" => (ZMod 2)[X]

private theorem units_zmod2_subsingleton : Subsingleton (ZMod 2)ˣ := by
  refine ⟨fun a b => ?_⟩
  have ha : a.val ≠ 0 := by
    intro h
    have h1 := a.val_inv
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hb : b.val ≠ 0 := by
    intro h
    have h1 := b.val_inv
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have ha1 : a.val = 1 := by
    have hv : ZMod.val a.val = 1 := by
      have hlt := ZMod.val_lt a.val
      have hne : ZMod.val a.val ≠ 0 := fun h =>
        ha (by rw [← ZMod.natCast_zmod_val a.val, h]; rfl)
      omega
    rw [← ZMod.natCast_zmod_val a.val, hv]
    rfl
  have hb1 : b.val = 1 := by
    have hv : ZMod.val b.val = 1 := by
      have hlt := ZMod.val_lt b.val
      have hne : ZMod.val b.val ≠ 0 := fun h =>
        hb (by rw [← ZMod.natCast_zmod_val b.val, h]; rfl)
      omega
    rw [← ZMod.natCast_zmod_val b.val, hv]
    rfl
  exact Units.ext (ha1.trans hb1.symm)

private theorem units_poly_subsingleton : Subsingleton A₂ˣ := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨r, hr, hur⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨s, hs, hvs⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have hrs : r = s :=
    congrArg Units.val (units_zmod2_subsingleton.elim (Units.mk0 r hr.ne_zero) (Units.mk0 s hs.ne_zero))
  exact Units.ext (by rw [← hur, ← hvs, hrs])

private theorem gcd_lcm_mul {D : ℕ} (Q₁ Q₂ : MonicDeg D) :
    gcd Q₁.1 Q₂.1 * lcm Q₁.1 Q₂.1 = Q₁.1 * Q₂.1 := by
  have : Subsingleton A₂ˣ := units_poly_subsingleton
  exact (associated_iff_eq (M := A₂)).mp (gcd_mul_lcm Q₁.1 Q₂.1)

private theorem lcm_ne_zero {D : ℕ} (Q₁ Q₂ : MonicDeg D) : lcm Q₁.1 Q₂.1 ≠ 0 := by
  have hassoc := gcd_lcm_mul Q₁ Q₂
  intro h
  rw [h, mul_zero] at hassoc
  exact Q₁.2.1.ne_zero ((mul_eq_zero.mp hassoc.symm).resolve_right Q₂.2.1.ne_zero)

private theorem gcd_lcm_deg {D : ℕ} (Q₁ Q₂ : MonicDeg D) :
    (gcd Q₁.1 Q₂.1).natDegree + (lcm Q₁.1 Q₂.1).natDegree = 2 * D := by
  have hG : gcd Q₁.1 Q₂.1 ≠ 0 := by
    intro h
    have hassoc := gcd_lcm_mul Q₁ Q₂
    rw [h, zero_mul] at hassoc
    exact Q₁.2.1.ne_zero ((mul_eq_zero.mp hassoc.symm).resolve_right Q₂.2.1.ne_zero)
  have hL : lcm Q₁.1 Q₂.1 ≠ 0 := lcm_ne_zero Q₁ Q₂
  have hassoc : gcd Q₁.1 Q₂.1 * lcm Q₁.1 Q₂.1 = Q₁.1 * Q₂.1 := gcd_lcm_mul Q₁ Q₂
  have h1 := Polynomial.natDegree_mul hG hL
  have h2 := Polynomial.natDegree_mul Q₁.2.1.ne_zero Q₂.2.1.ne_zero
  rw [hassoc] at h1
  rw [Q₁.2.2, Q₂.2.2] at h2
  omega

private theorem card_dvd_le {n : ℕ} (L : A₂) (hL : L.Monic) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
      2 ^ (n - L.natDegree) := by
  let f : Polynomial.degreeLT (ZMod 2) n → Polynomial.degreeLT (ZMod 2) (n - L.natDegree) :=
    fun H => ⟨if h : L ∣ H.1 then H.1 /ₘ L else 0, by
      rw [Polynomial.mem_degreeLT]
      split_ifs with h
      · by_cases hH0 : H.1 = 0
        · rw [hH0, Polynomial.zero_divByMonic, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hlt : H.1.natDegree < n := by
            have h1 := Polynomial.mem_degreeLT.mp H.2
            rw [Polynomial.degree_eq_natDegree hH0] at h1
            exact WithBot.coe_lt_coe.mp h1
          have hq0 : H.1 /ₘ L ≠ 0 := by
            intro hq
            have hd := Polynomial.modByMonic_add_div H.1 L
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr h, zero_add, hq, mul_zero] at hd
            exact hH0 hd.symm
          have hdeg : (H.1 /ₘ L).natDegree < n - L.natDegree := by
            rw [Polynomial.natDegree_divByMonic H.1 hL]
            have hle := Polynomial.natDegree_le_of_dvd h hH0
            omega
          rw [Polynomial.degree_eq_natDegree hq0]
          exact WithBot.coe_lt_coe.mpr hdeg
      · rw [Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _⟩
  refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans_eq
    (Char2Chowla.Part16.card_degreeLT_zmod2 _)
  intro H₁ h1 H₂ h2 heq
  have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
  have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
  have hq : H₁.1 /ₘ L = H₂.1 /ₘ L := by
    have hq' := congrArg Subtype.val heq
    dsimp only [f] at hq'
    rwa [dite_eq_left m1.2, dite_eq_left m2.2] at hq'
  have d1 := Polynomial.modByMonic_add_div H₁.1 L
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr m1.2, zero_add] at d1
  have d2 := Polynomial.modByMonic_add_div H₂.1 L
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr m2.2, zero_add] at d2
  exact Subtype.ext (by rw [← d1, ← d2, hq])

private theorem card_gcd_deg_le {D d : ℕ} :
    ((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
      (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card ≤
      2 ^ d * 2 ^ (D - d) * 2 ^ (D - d) := by
  let G : MonicDeg D × MonicDeg D → A₂ := fun p => gcd p.1.1 p.2.1
  have hG0 : ∀ p, G p ≠ 0 := by
    intro p h
    dsimp only [G] at h
    rcases gcd_dvd_left p.1.1 p.2.1 with ⟨c, hc⟩
    rw [h, zero_mul] at hc
    exact p.1.2.1.ne_zero hc
  have hGdvd : ∀ p, G p ∣ p.1.1 ∧ G p ∣ p.2.1 :=
    fun p => ⟨gcd_dvd_left p.1.1 p.2.1, gcd_dvd_right p.1.1 p.2.1⟩
  have hq : ∀ p, (p.1.1 /ₘ G p).Monic ∧ (p.1.1 /ₘ G p).natDegree = D - (G p).natDegree ∧
      (p.2.1 /ₘ G p).Monic ∧ (p.2.1 /ₘ G p).natDegree = D - (G p).natDegree := by
    intro p
    have hq1 : p.1.1 /ₘ G p ≠ 0 := by
      intro h
      have hd := Polynomial.modByMonic_add_div p.1.1 (G p)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p))).mpr (hGdvd p).1,
        zero_add, h, mul_zero] at hd
      exact p.1.2.1.ne_zero hd.symm
    have hq2 : p.2.1 /ₘ G p ≠ 0 := by
      intro h
      have hd := Polynomial.modByMonic_add_div p.2.1 (G p)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p))).mpr (hGdvd p).2,
        zero_add, h, mul_zero] at hd
      exact p.2.2.1.ne_zero hd.symm
    refine ⟨monic_of_ne_zero hq1, ?_, monic_of_ne_zero hq2, ?_⟩
    · rw [Polynomial.natDegree_divByMonic p.1.1 (monic_of_ne_zero (hG0 p)), p.1.2.2]
    · rw [Polynomial.natDegree_divByMonic p.2.1 (monic_of_ne_zero (hG0 p)), p.2.2.2]
  let f : MonicDeg D × MonicDeg D → MonicDeg d × MonicDeg (D - d) × MonicDeg (D - d) := fun p =>
    if h : (G p).natDegree = d then
      (⟨G p, monic_of_ne_zero (hG0 p), h⟩,
        ⟨p.1.1 /ₘ G p, (hq p).1, by rw [(hq p).2.1, h]⟩,
        ⟨p.2.1 /ₘ G p, (hq p).2.2.1, by rw [(hq p).2.2.2, h]⟩)
    else
      (⟨X ^ d, Polynomial.monic_X_pow (R := ZMod 2) d, Polynomial.natDegree_X_pow d⟩,
        ⟨X ^ (D - d), Polynomial.monic_X_pow (R := ZMod 2) (D - d), Polynomial.natDegree_X_pow (D - d)⟩,
        ⟨X ^ (D - d), Polynomial.monic_X_pow (R := ZMod 2) (D - d), Polynomial.natDegree_X_pow (D - d)⟩)
  refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans_eq ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
    have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
    have hG : G p₁ = G p₂ := by
      have h1 := congrArg Prod.fst heq
      dsimp only [f] at h1
      rw [dite_eq_left m1.2, dite_eq_left m2.2] at h1
      dsimp only at h1
      exact congrArg Subtype.val h1
    have hQ1 : p₁.1.1 /ₘ G p₁ = p₂.1.1 /ₘ G p₂ := by
      have h1 := congrArg (fun q => q.2.1.1) heq
      dsimp only [f] at h1
      rw [dite_eq_left m1.2, dite_eq_left m2.2] at h1
      dsimp only at h1
      exact h1
    have hQ2 : p₁.2.1 /ₘ G p₁ = p₂.2.1 /ₘ G p₂ := by
      have h1 := congrArg (fun q => q.2.2.1) heq
      dsimp only [f] at h1
      rw [dite_eq_left m1.2, dite_eq_left m2.2] at h1
      dsimp only at h1
      exact h1
    have d1 := Polynomial.modByMonic_add_div p₁.1.1 (G p₁)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₁))).mpr (hGdvd p₁).1, zero_add] at d1
    have d2 := Polynomial.modByMonic_add_div p₂.1.1 (G p₂)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₂))).mpr (hGdvd p₂).1, zero_add] at d2
    have e1 := Polynomial.modByMonic_add_div p₁.2.1 (G p₁)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₁))).mpr (hGdvd p₁).2, zero_add] at e1
    have e2 := Polynomial.modByMonic_add_div p₂.2.1 (G p₂)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero (hG0 p₂))).mpr (hGdvd p₂).2, zero_add] at e2
    exact Prod.ext (Subtype.ext (by rw [← d1, ← d2, hQ1, hG])) (Subtype.ext (by rw [← e1, ← e2, hQ2, hG]))
  · have hcard : Fintype.card (MonicDeg d × MonicDeg (D - d) × MonicDeg (D - d)) =
        2 ^ d * 2 ^ (D - d) * 2 ^ (D - d) := by
      rw [Fintype.card_prod, Fintype.card_prod]
      simp only [card_monic_deg_zmod2, mul_assoc]
    exact hcard

private theorem sum_gcd_pow_le (D : ℕ) :
    (∑ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree) ≤
      ((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D) := by
  have hGdeg : ∀ p : MonicDeg D × MonicDeg D, (gcd p.1.1 p.2.1).natDegree ≤ D := by
    intro p
    have hd := gcd_dvd_left p.1.1 p.2.1
    exact (Polynomial.natDegree_le_of_dvd hd p.1.2.1.ne_zero).trans_eq p.1.2.2
  have hsplit : ∀ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree =
      ∑ d ∈ Finset.range (D + 1), if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0 := by
    intro p
    have hp : (gcd p.1.1 p.2.1).natDegree ∈ Finset.range (D + 1) :=
      Finset.mem_range.mpr (by have := hGdeg p; omega)
    rw [Finset.sum_ite_eq, ite_eq_left hp]
  have h1 : (∑ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree) =
      ∑ p : MonicDeg D × MonicDeg D, ∑ d ∈ Finset.range (D + 1),
        if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0 :=
    Finset.sum_congr rfl fun p _ => hsplit p
  rw [h1, Finset.sum_comm (s := (Finset.univ : Finset (MonicDeg D × MonicDeg D))) (t := Finset.range (D + 1))]
  have h2 : ∀ d : ℕ, (∑ p : MonicDeg D × MonicDeg D,
      if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0) =
      (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
        (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ) := by
    intro d
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : (∑ d ∈ Finset.range (D + 1), ∑ p : MonicDeg D × MonicDeg D,
      if (gcd p.1.1 p.2.1).natDegree = d then (2 : ℝ) ^ d else 0) =
      ∑ d ∈ Finset.range (D + 1), (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
        (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ) :=
    Finset.sum_congr rfl fun d _ => h2 d
  rw [h3]
  calc (∑ d ∈ Finset.range (D + 1), (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
          (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ))
      ≤ ∑ _d ∈ Finset.range (D + 1), (2 : ℝ) ^ (2 * D) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdD : d ≤ D := by have := Finset.mem_range.mp hd; omega
        have hc : (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
            (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ) ≤
            (2 : ℝ) ^ d * (2 : ℝ) ^ (D - d) * (2 : ℝ) ^ (D - d) := by
          exact_mod_cast card_gcd_deg_le (D := D) (d := d)
        calc (2 : ℝ) ^ d * (((Finset.univ : Finset (MonicDeg D × MonicDeg D)).filter
              (fun p => (gcd p.1.1 p.2.1).natDegree = d)).card : ℝ)
            ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (2 : ℝ) ^ (D - d) * (2 : ℝ) ^ (D - d)) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (2 : ℝ) ^ (2 * D) := by
              rw [← pow_add, ← pow_add, ← pow_add]
              congr 1
              omega
    _ = ((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D) := by simp [Finset.card_range]

/-- Second moment of the truncated divisor function over the nonzero shifts:
`∑_{H ∈ V_n \ {0}} τ_D(H)² ≤ (D + 1) 2^n`. -/
theorem sum_monicDivisorCount_sq_le (n D : ℕ) :
    (∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).erase 0,
      (monicDivisorCount D H.1 : ℝ) ^ 2) ≤ ((D : ℝ) + 1) * (2 : ℝ) ^ n := by
  let S : Finset (Polynomial.degreeLT (ZMod 2) n) :=
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).erase 0
  let cnt : MonicDeg D → MonicDeg D → ℕ :=
    fun Q₁ Q₂ => (S.filter (fun H => Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1)).card
  have hexp : ∀ H : Polynomial.degreeLT (ZMod 2) n, (monicDivisorCount D H.1 : ℝ) ^ 2 =
      ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, if Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1 then (1 : ℝ) else 0 := by
    intro H
    have hcard : (monicDivisorCount D H.1 : ℝ) =
        ∑ Q : MonicDeg D, if Q.1 ∣ H.1 then (1 : ℝ) else 0 := by
      unfold monicDivisorCount
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun Q _ => ?_
      split_ifs <;> norm_num
    rw [hcard, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q₂ _ => ?_
    by_cases h1 : Q₁.1 ∣ H.1 <;> by_cases h2 : Q₂.1 ∣ H.1 <;> simp [h1, h2]
  simp_rw [hexp]
  have hswap : (∑ H ∈ S, ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D,
      if Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1 then (1 : ℝ) else 0) =
      ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, (cnt Q₁ Q₂ : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (∑ H ∈ S, ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D,
      if Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1 then (1 : ℝ) else 0) ≤ ((D : ℝ) + 1) * (2 : ℝ) ^ n
  rw [hswap]
  have hterm : ∀ Q₁ Q₂ : MonicDeg D, (cnt Q₁ Q₂ : ℝ) ≤
      (2 : ℝ) ^ ((n : ℤ) - (lcm Q₁.1 Q₂.1).natDegree) := by
    intro Q₁ Q₂
    let L := lcm Q₁.1 Q₂.1
    have hL0 : L ≠ 0 := lcm_ne_zero Q₁ Q₂
    have hsub : S.filter (fun H => Q₁.1 ∣ H.1 ∧ Q₂.1 ∣ H.1) ⊆
        ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).erase 0 := by
      intro H hH
      have hm := Finset.mem_filter.mp hH
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm.1).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lcm_dvd hm.2.1 hm.2.2⟩⟩
    have h0 : (0 : Polynomial.degreeLT (ZMod 2) n) ∈
        (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_zero L⟩
    have hle : cnt Q₁ Q₂ ≤ 2 ^ (n - L.natDegree) := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0] at h1
      have h2 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
          2 ^ (n - L.natDegree) := card_dvd_le L (monic_of_ne_zero hL0)
      exact h1.trans ((Nat.sub_le _ 1).trans h2)
    by_cases hdn : L.natDegree ≤ n
    · have h1 : ((2 ^ (n - L.natDegree) : ℕ) : ℝ) = (2 : ℝ) ^ (n - L.natDegree) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ (n - L.natDegree) = (2 : ℝ) ^ ((n : ℤ) - (L.natDegree : ℤ)) := by
        rw [← zpow_natCast]
        exact congrArg ((2 : ℝ) ^ ·) (Nat.cast_sub (R := ℤ) hdn)
      exact (by exact_mod_cast hle : (cnt Q₁ Q₂ : ℝ) ≤ ((2 ^ (n - L.natDegree) : ℕ) : ℝ)).trans
        (h1.le.trans h2.le)
    · have hnd : n - L.natDegree = 0 := by omega
      have hcnt : cnt Q₁ Q₂ = 0 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h0] at h1
        have h2 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
            1 := by
          have h3 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card ≤
              2 ^ (n - L.natDegree) := card_dvd_le L (monic_of_ne_zero hL0)
          rw [hnd] at h3
          exact h3
        have h4 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).filter (fun H => L ∣ H.1)).card - 1 = 0 := by
          omega
        exact Nat.eq_zero_of_le_zero (h1.trans h4.le)
      rw [hcnt]
      simp only [Nat.cast_zero]
      positivity
  have hfactor : ∀ Q₁ Q₂ : MonicDeg D, (2 : ℝ) ^ ((n : ℤ) - ((lcm Q₁.1 Q₂.1).natDegree : ℤ)) =
      (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (2 : ℝ) ^ ((gcd Q₁.1 Q₂.1).natDegree : ℤ) := by
    intro Q₁ Q₂
    have h := gcd_lcm_deg Q₁ Q₂
    have hz : (n : ℤ) - ((lcm Q₁.1 Q₂.1).natDegree : ℤ) =
        ((n : ℤ) - 2 * (D : ℤ)) + ((gcd Q₁.1 Q₂.1).natDegree : ℤ) := by omega
    exact (congrArg ((2 : ℝ) ^ ·) hz).trans (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _)
  calc (∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, (cnt Q₁ Q₂ : ℝ))
      ≤ ∑ Q₁ : MonicDeg D, ∑ Q₂ : MonicDeg D, (2 : ℝ) ^ ((n : ℤ) - (lcm Q₁.1 Q₂.1).natDegree) :=
        Finset.sum_le_sum fun Q₁ _ => Finset.sum_le_sum fun Q₂ _ => hterm Q₁ Q₂
    _ = (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) *
          ∑ p : MonicDeg D × MonicDeg D, (2 : ℝ) ^ (gcd p.1.1 p.2.1).natDegree := by
        simp_rw [hfactor, ← Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        congr 1
    _ ≤ (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D)) :=
        mul_le_mul_of_nonneg_left (sum_gcd_pow_le D) (by positivity)
    _ = ((D : ℝ) + 1) * (2 : ℝ) ^ n := by
        have hpow : (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (2 : ℝ) ^ (2 * D) = (2 : ℝ) ^ n := by
          have hexp : ((n : ℤ) - 2 * (D : ℤ)) + ((2 * D : ℕ) : ℤ) = (n : ℤ) := by push_cast; omega
          rw [← zpow_natCast (2 : ℝ) (2 * D), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hexp, zpow_natCast]
        calc (2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (((D : ℝ) + 1) * (2 : ℝ) ^ (2 * D))
            = ((D : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℤ) - 2 * (D : ℤ)) * (2 : ℝ) ^ (2 * D)) := by ring
          _ = ((D : ℝ) + 1) * (2 : ℝ) ^ n := by rw [hpow]

/-- **BDH variance bound for the Liouville function**:
`V_BDH(n, D) ≤ C (2^{D - n} + √(D + 1)/(n + 1))` for `1 ≤ D < n`. -/
theorem thm_liouville_bdh_level_one :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ D → D < n →
      lambdaBdhVariance n D ≤ C * ((2 : ℝ) ^ ((D : ℤ) - n) + Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)) := by
  obtain ⟨C₂, hC₂, hU2⟩ := thm_liouville_gowers_u2
  refine ⟨1 + Real.sqrt C₂, by positivity, fun n D hD1 hDn => ?_⟩
  have hD : D ≤ n := by omega
  let Vn : Finset A₂ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val
  have hmean : lambdaMeanSq n ≤ 1 := by
    unfold lambdaMeanSq
    have h1 : ∀ F : MonicDeg n, ((lambdaZMod2 F.1 : ℝ)) ^ 2 ≤ 1 := by
      intro F
      have ha : |(lambdaZMod2 F.1 : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast abs_lambda_le_one F.1
      rw [← sq_abs]
      have h2 := pow_le_pow_left₀ (abs_nonneg ((lambdaZMod2 F.1 : ℝ))) ha 2
      exact h2.trans_eq (by norm_num)
    calc (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, ((lambdaZMod2 F.1 : ℝ)) ^ 2
        ≤ (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => h1 F) (by positivity)
      _ = 1 := by simp [card_monic_deg_zmod2]
  have hcs : (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ^ 2 ≤
      (((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (C₂ / ((n : ℝ) + 1) ^ 2)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Vn.erase 0)
      (fun H => (monicDivisorCount D H : ℝ)) (fun H => lambdaShiftCorr n H)
    have hτ : (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) ^ 2) ≤ ((D : ℝ) + 1) * (2 : ℝ) ^ n := by
      have herase : Vn.erase 0 =
          ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).erase 0).image Subtype.val := by
        ext x
        constructor
        · intro hx
          obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
          exact Finset.mem_image.mpr ⟨H, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
        · intro hx
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨H, Finset.mem_univ _, rfl⟩⟩
          intro h
          have hH0 : H = 0 := Subtype.ext h
          exact (Finset.mem_erase.mp hH).1 hH0
      rw [herase, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact sum_monicDivisorCount_sq_le n D
    have hC : (∑ H ∈ Vn.erase 0, (lambdaShiftCorr n H) ^ 2) ≤ (2 : ℝ) ^ n * (C₂ / ((n : ℝ) + 1) ^ 2) := by
      have hsub : (∑ H ∈ Vn.erase 0, (lambdaShiftCorr n H) ^ 2) ≤ ∑ H ∈ Vn, (lambdaShiftCorr n H) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Vn) (fun _ _ _ => sq_nonneg _)
      have himg : (∑ H ∈ Vn, (lambdaShiftCorr n H) ^ 2) =
          ∑ H : Polynomial.degreeLT (ZMod 2) n, (lambdaShiftCorr n H.1) ^ 2 :=
        Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
      exact hsub.trans (by rw [himg, sum_lambdaShiftCorr_sq]; exact mul_le_mul_of_nonneg_left (hU2 n) (by positivity))
    exact h1.trans (mul_le_mul hτ hC (by positivity) (by positivity))
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ^ 2 ≤
      (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1)) ^ 2 := by
    refine hcs.trans ?_
    have hy : (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1)) ^ 2 =
        (C₂ * ((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂.le, Real.sq_sqrt (by positivity)]
      ring
    rw [hy]
    have hring : (((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (C₂ / ((n : ℝ) + 1) ^ 2)) =
        (C₂ * ((D : ℝ) + 1) * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) := by ring
    rw [hring]
  have hy0 : 0 ≤ Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by positivity
  have habs := (abs_le_of_sq_le_sq' hsq hy0).2
  have hmain : (2 : ℝ) ^ (-(n : ℤ)) * (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ≤
      Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) := by
    have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n / ((n : ℝ) + 1)) =
        Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
      have hinv : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ (by positivity)
      calc ((2 : ℝ) ^ n)⁻¹ * (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * (2 : ℝ) ^ n * ((n : ℝ) + 1)⁻¹)
          = (Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) := by ring
        _ = Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := by rw [hinv, mul_one]
    rw [← h2]
    exact mul_le_mul_of_nonneg_left habs (by positivity)
  rw [lambda_bdh_variance_exact_identity n D hD]
  change (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n +
      (2 : ℝ) ^ (-(n : ℤ)) * (∑ H ∈ Vn.erase 0, (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H) ≤ _
  have hA : (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n ≤ (2 : ℝ) ^ ((D : ℤ) - n) := by
    calc (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n
        ≤ (2 : ℝ) ^ ((D : ℤ) - n) * 1 :=
          mul_le_mul_of_nonneg_left hmean (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((D : ℤ) - n))
      _ = (2 : ℝ) ^ ((D : ℤ) - n) := mul_one _
  have hB : Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) ≤
      (1 + Real.sqrt C₂) * (Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)) := by
    have hle : Real.sqrt C₂ ≤ 1 + Real.sqrt C₂ := by linarith
    have hmul : Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) ≤ (1 + Real.sqrt C₂) * Real.sqrt ((D : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    calc Real.sqrt C₂ * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)
        ≤ (1 + Real.sqrt C₂) * Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hmul hn0.le
      _ = (1 + Real.sqrt C₂) * (Real.sqrt ((D : ℝ) + 1) / ((n : ℝ) + 1)) := by ring
  have hA' : (2 : ℝ) ^ ((D : ℤ) - n) ≤ (1 + Real.sqrt C₂) * (2 : ℝ) ^ ((D : ℤ) - n) := by
    have hle : (1 : ℝ) ≤ 1 + Real.sqrt C₂ := by linarith [Real.sqrt_nonneg C₂]
    calc (2 : ℝ) ^ ((D : ℤ) - n) = 1 * (2 : ℝ) ^ ((D : ℤ) - n) := (one_mul _).symm
      _ ≤ (1 + Real.sqrt C₂) * (2 : ℝ) ^ ((D : ℤ) - n) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  linarith

end Char2Chowla.Part26
