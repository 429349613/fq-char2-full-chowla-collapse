/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2DAPBridge
import Char2Chowla.Part25a2IsotropicShortInterval

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2E: AP Regime 0–4 Slice Assembly Engine

Provides the reusable AP Regime 0–4 slice engine for `Part25c2PointwiseAPChowla`:
1. `ap_gcd_shift_eq` & `ap_quot_shift_props`: exact identity
   `(a₁ + S * G + v) /ₘ gcd (a₁ + S * G + v) S = c'_v + S'_v * G` with `IsCoprime c'_v S'_v`.
2. `ap_greedyBinPack_bounds`: bin-count (`≤ 2*L + 1`) and prime-count (`≤ L * m`) bounds.
3. `ap_exists_large_m_params`: explicit asymptotic thresholds (`M₀`, `j₀`, `hstar`, `D₀`).
4. `ap_regime012_4bi_density`: Regimes 0, 1, 2 (two-case split `j₀ ≤ deg Qfn` vs `deg Qfn < j₀`), and 4b-i.
5. `ap_regime3_L1`, `ap_regime4_L1`, and `ap_unified_slice_L1`: full AP slice bound `O_h((deg Q_fn + 1) * K / m)`.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25c2E

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25a2
open Char2Chowla.Part25c2B
open Char2Chowla.Part25c2C
open Char2Chowla.Part25c2D1
open Char2Chowla.Part25c2D2
open scoped Classical

/-! ## §1. Exact AP Shift-Quotient Identity & Greedy Packing Bounds -/

theorem ap_gcd_shift_eq {S c G : (ZMod 2)[X]} (hSm : S.Monic) :
    EuclideanDomain.gcd (c + S * G) S = EuclideanDomain.gcd c S := by
  set g1 := EuclideanDomain.gcd (c + S * G) S
  set g2 := EuclideanDomain.gcd c S
  have hg10 : g1 ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hg20 : g2 ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have h12 : g1 ∣ g2 := EuclideanDomain.dvd_gcd (by
    have hsum : c = (c + S * G) + S * G := by linear_combination -S * G * Char2Chowla.Part17d.two_eq_zero_poly
    rw [hsum]; exact dvd_add (EuclideanDomain.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) G))
    (EuclideanDomain.gcd_dvd_right _ _)
  have h21 : g2 ∣ g1 := EuclideanDomain.dvd_gcd
    (dvd_add (EuclideanDomain.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) G))
    (EuclideanDomain.gcd_dvd_right _ _)
  exact Polynomial.eq_of_monic_of_associated (monic_of_ne_zero hg10) (monic_of_ne_zero hg20) (associated_of_dvd_dvd h12 h21)

theorem ap_quot_shift_props {S c : (ZMod 2)[X]} {dG : ℕ} (hSm : S.Monic) (hdG : 1 ≤ dG)
    (hc : c.natDegree < S.natDegree + dG) :
    let g := EuclideanDomain.gcd c S
    let S' := S /ₘ g
    let c' := c /ₘ g
    S'.Monic ∧ IsCoprime c' S' ∧ S'.natDegree ≤ S.natDegree ∧
      c'.natDegree < S'.natDegree + dG ∧
      ∀ G : (ZMod 2)[X], (c + S * G) /ₘ EuclideanDomain.gcd (c + S * G) S = c' + S' * G := by
  intro g S' c'
  have hg0 : g ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgm : g.Monic := monic_of_ne_zero hg0
  have hSg : S = g * S' := by
    have hd := Polynomial.modByMonic_add_div S g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_right _ _), zero_add] at hd; exact hd.symm
  have hcg : c = g * c' := by
    have hd := Polynomial.modByMonic_add_div c g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_left _ _), zero_add] at hd; exact hd.symm
  have hS'm : S'.Monic := monic_of_ne_zero (fun h0 => hSm.ne_zero (by rw [hSg, h0, mul_zero]))
  have hcop : IsCoprime c' S' := by
    refine ⟨EuclideanDomain.gcdA c S, EuclideanDomain.gcdB c S, mul_left_cancel₀ hg0 ?_⟩
    calc g * (EuclideanDomain.gcdA c S * c' + EuclideanDomain.gcdB c S * S')
        = (g * c') * EuclideanDomain.gcdA c S + (g * S') * EuclideanDomain.gcdB c S := by ring
      _ = c * EuclideanDomain.gcdA c S + S * EuclideanDomain.gcdB c S := by rw [← hcg, ← hSg]
      _ = g * 1 := by rw [mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab c S).symm
  have hSd : S.natDegree = g.natDegree + S'.natDegree := by
    conv_lhs => rw [hSg]; exact Polynomial.natDegree_mul hg0 hS'm.ne_zero
  have hc'lt : c'.natDegree < S'.natDegree + dG := by
    by_cases hc'0 : c' = 0
    · rw [hc'0, Polynomial.natDegree_zero]; by_contra hle; push Not at hle
      have hc0 : c = 0 := by rw [hcg, hc'0, mul_zero]
      rw [hc0, Polynomial.natDegree_zero] at hc; omega
    · have hcd : c.natDegree = g.natDegree + c'.natDegree := by
        conv_lhs => rw [hcg]; exact Polynomial.natDegree_mul hg0 hc'0
      omega
  refine ⟨hS'm, hcop, by omega, hc'lt, fun G => ?_⟩
  rw [ap_gcd_shift_eq hSm]
  have heq : c + S * G = g * (c' + S' * G) := by rw [hcg, hSg]; ring
  rw [heq, Polynomial.mul_divByMonic_cancel_left _ hgm]

theorem ap_greedyBinPack_bounds {L m m_box j₀ d : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hQfn_le : 100 * L * Qfn.natDegree ≤ m)
    (hdm : d ≤ m) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hM_mon : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ (F₁ + v).natDegree = d)
    (T : Finset (ZMod 2)[X]) :
    let mAP := m_box - Qfn.natDegree
    let Ps := (apCopLargePrimes h S Qfn F₁ j₀ \ T).toList
    let Bs := greedyBinPack (mAP - j₀) Ps
    let Sh := apSharedLargePrimes h S Qfn F₁ j₀
    Bs.length + 1 ≤ 2 * L + 1 ∧
      (∑ r : Fin (Bs.length + 1), (irredSupp (((∏ P ∈ Sh, P) :: Bs)[r.1]'(by rw [List.length_cons]; exact r.2))).card) ≤ L * m := by
  intro mAP Ps Bs Sh
  have hLpr : ∀ P ∈ largePrimes h F₁ j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  have hPsmem : ∀ P ∈ Ps, P ∈ largePrimes h F₁ j₀ := fun P hP =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1).1
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hLpr P (hPsmem P hP)
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => monic_of_ne_zero (hPs_pr P hP).ne_zero
  have hLP_sum : ∑ P ∈ largePrimes h F₁ j₀, P.natDegree ≤ L * m := by
    have h1 : ∑ P ∈ largePrimes h F₁ j₀, P.natDegree ≤
        ∑ v ∈ fibreShifts h, ∑ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h), P.natDegree := by
      have aux : ∀ s : Finset (ZMod 2)[X], (∑ P ∈ s.biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h)), P.natDegree) ≤
          ∑ v ∈ s, ∑ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h), P.natDegree := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := (irredSupp (sqfreePart (F₁ + a))).filter (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h))
            (s₂ := s.biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h)))
            (f := Polynomial.natDegree); omega
      exact aux (fibreShifts h)
    calc _ ≤ ∑ v ∈ fibreShifts h, d := h1.trans (Finset.sum_le_sum (fun v hv => by
            set S_v := (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h)
            have hprod_dvd : (∏ P ∈ S_v, P) ∣ F₁ + v := by
              rw [prod_primes_dvd_iff _ (fun _ hP => prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1)]
              intro P hP; have h1 := (Finset.mem_filter.mp hP).1
              exact dvd_trans ((dvd_iff_mult_pos (prime_of_mem_irredSupp h1) (sqfreePart_ne_zero _)).mpr (mult_pos_of_mem_irredSupp h1))
                ⟨sqfullPart (F₁ + v), eq_sqfreePart_mul_sqfullPart (hM_mon v hv).1.ne_zero⟩
            have hle := Polynomial.natDegree_le_of_dvd hprod_dvd (hM_mon v hv).1.ne_zero
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero),
              (hM_mon v hv).2] at hle; exact hle))
      _ = (fibreShifts h).card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * m := Nat.mul_le_mul (fibreShifts_card_le h) hdm
  have hPs_sum : (Ps.map Polynomial.natDegree).sum ≤ L * m := by
    have hmap : (Ps.map Polynomial.natDegree).sum = ∑ P ∈ apCopLargePrimes h S Qfn F₁ j₀ \ T, P.natDegree := by
      dsimp only [Ps]; rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hmap]
    exact (Finset.sum_le_sum_of_subset (fun P hP => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP).1).1)).trans hLP_sum
  have hlen : Bs.length ≤ 2 * L := by
    refine card_greedyBinPack_le_two_mul_s (W := mAP - j₀) (s := L) hL hPs_mon ?_
    have h1 : 2 * (Ps.map Polynomial.natDegree).sum ≤ 2 * (L * m) := Nat.mul_le_mul_left 2 hPs_sum
    have hQ2L : (2 * L + 1) * Qfn.natDegree ≤ m / 20 := by
      have h3 : (2 * L + 1) * Qfn.natDegree ≤ 3 * L * Qfn.natDegree := Nat.mul_le_mul_right _ (by omega)
      have h20 : 20 * (3 * L * Qfn.natDegree) ≤ m := by nlinarith only [hQfn_le]
      omega
    have hΔ : (2 * L + 1) * ((m - m_box) + Qfn.natDegree + j₀) ≤ m / 2 := by
      have hrew : (2 * L + 1) * ((m - m_box) + Qfn.natDegree + j₀) =
          (2 * L + 1) * (m - m_box) + (2 * L + 1) * Qfn.natDegree + (2 * L + 1) * j₀ := by ring
      omega
    have hm_sub : m ≤ (mAP - j₀) + ((m - m_box) + Qfn.natDegree + j₀) := by dsimp only [mAP]; omega
    have hmul : (2 * L + 1) * m ≤ (2 * L + 1) * (mAP - j₀) + (2 * L + 1) * ((m - m_box) + Qfn.natDegree + j₀) := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ hm_sub
    have h2Lm : (2 * L + 1) * m = 2 * (L * m) + m := by ring
    have h2L1 : (2 * L + 1) * (mAP - j₀ + 1) = (2 * L + 1) * (mAP - j₀) + (2 * L + 1) := by ring
    omega
  have hcard_all : (∑ r : Fin (Bs.length + 1), (irredSupp (((∏ P ∈ Sh, P) :: Bs)[r.1]'(by rw [List.length_cons]; exact r.2))).card) ≤ L * m := by
    have hSh_pr : ∀ P ∈ Sh, Prime P := fun P hP => hLpr P (Finset.mem_filter.mp hP).1
    have hSh_m : (∏ P ∈ Sh, P).Monic := Polynomial.monic_prod_of_monic Sh _ (fun P hP => monic_of_ne_zero (hSh_pr P hP).ne_zero)
    have hSh_ir : irredSupp (∏ P ∈ Sh, P) = Sh := by
      ext P; constructor
      · intro hP; have hPr := prime_of_mem_irredSupp hP
        obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hSh_m.ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
        rwa [prime_dvd_prime_eq hPr (hSh_pr Q hQ) hPQ]
      · intro hP; exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos (hSh_pr P hP) hSh_m.ne_zero).mp (Finset.dvd_prod_of_mem _ hP)))
    have hdisj_Sh_Ps : Disjoint Sh (apCopLargePrimes h S Qfn F₁ j₀ \ T) := Finset.disjoint_left.mpr (fun P h1 h2 =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.1 (Finset.mem_filter.mp h1).2.1)
    have hsum_Bs : (∑ r : Fin Bs.length, (irredSupp Bs[r.1]).card) ≤ (apCopLargePrimes h S Qfn F₁ j₀ \ T).card := by
      have hpw := greedyBinPack_pairwise_coprime (W := mAP - j₀) hPs_pr (Finset.nodup_toList _)
      have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin Bs.length)), ∀ j ∈ (Finset.univ : Finset (Fin Bs.length)),
          i ≠ j → Disjoint (irredSupp Bs[i.1]) (irredSupp Bs[j.1]) := fun i _ j _ hij => Finset.disjoint_left.mpr (fun P h1 h2 => by
        have hPr := prime_of_mem_irredSupp h1
        have hcop : IsCoprime Bs[i.1] Bs[j.1] := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt
          · exact (List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hgt).symm
        exact hPr.not_isUnit (hcop.isUnit_of_dvd'
          ((dvd_iff_mult_pos hPr (greedyBinPack_monic hPs_mon _ (List.getElem_mem i.2)).ne_zero).mpr (mult_pos_of_mem_irredSupp h1))
          ((dvd_iff_mult_pos hPr (greedyBinPack_monic hPs_mon _ (List.getElem_mem j.2)).ne_zero).mpr (mult_pos_of_mem_irredSupp h2))))
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card (fun P hP => ?_)
      obtain ⟨r, _, hPr⟩ := Finset.mem_biUnion.mp hP
      exact Finset.mem_toList.mp (greedyBinPack_irredSupp_subset hPs_pr _ (List.getElem_mem r.2) P hPr)
    have hsplit : (∑ r : Fin (Bs.length + 1), (irredSupp (((∏ P ∈ Sh, P) :: Bs)[r.1]'(by rw [List.length_cons]; exact r.2))).card) =
        Sh.card + ∑ r : Fin Bs.length, (irredSupp Bs[r.1]).card := by rw [Fin.sum_univ_succ]; simp [hSh_ir]
    rw [hsplit]
    have hcard_le_sum : (largePrimes h F₁ j₀).card ≤ ∑ P ∈ largePrimes h F₁ j₀, P.natDegree := by
      calc (largePrimes h F₁ j₀).card = ∑ _P ∈ largePrimes h F₁ j₀, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hLpr P hP).irreducible)
    have hunion_sub : Sh ∪ (apCopLargePrimes h S Qfn F₁ j₀ \ T) ⊆ largePrimes h F₁ j₀ := Finset.union_subset
      (fun P hP => (Finset.mem_filter.mp hP).1) (fun P hP => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hP).1).1)
    have htot : Sh.card + (apCopLargePrimes h S Qfn F₁ j₀ \ T).card ≤ (largePrimes h F₁ j₀).card := by
      rw [← Finset.card_union_of_disjoint hdisj_Sh_Ps]; exact Finset.card_le_card hunion_sub
    omega
  exact ⟨by omega, hcard_all⟩

/-! ## §2. Explicit AP Asymptotic Thresholds (`ap_exists_large_m_params`) -/

theorem nat_log_pow_le_m (k : ℕ) :
    ∃ M : ℕ, 16 ≤ M ∧ ∀ m : ℕ, M ≤ m → ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ k ≤ (m : ℝ) := by
  obtain ⟨M₁, _, hM1⟩ := exists_pow_le_exp_linear k (c := Real.log 2 / 2) (by positivity)
  refine ⟨max (M₁ ^ k + 1) 16, by omega, fun m hm => ?_⟩
  set t := Nat.log 2 (m + 2) + 1
  by_cases ht : t < M₁
  · exact_mod_cast ((Nat.pow_le_pow_left (le_of_lt ht) k).trans (by omega : M₁ ^ k ≤ m))
  · push Not at ht
    have h1 := hM1 t ht
    have h2 : Real.exp (Real.log 2 / 2 * (t : ℝ)) ≤ (m : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (m + 2)) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hsq : Real.exp (Real.log 2 / 2 * (t : ℝ)) ^ 2 = (2 : ℝ) ^ t := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log 2 / 2 * (t : ℝ)) = Real.log 2 * (t : ℝ) by push_cast; ring,
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      have h2t : (2 : ℝ) ^ t ≤ (m : ℝ) ^ 2 := by
        have h2t1 : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (Nat.log 2 (m + 2)) := by dsimp only [t]; rw [pow_succ, mul_comm]
        have hm16 : 16 ≤ m := by omega
        have hm2 : 2 * ((m + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : 2 * (m + 2) ≤ m * m := by nlinarith only [hm16]
          exact_mod_cast (by simpa [sq] using this : 2 * (m + 2) ≤ m ^ 2)
        linarith
      nlinarith [Real.exp_pos (Real.log 2 / 2 * (t : ℝ)), show (0 : ℝ) ≤ (m : ℝ) by positivity]
    exact h1.trans h2

private theorem ap_params_rankin_and_log {L m E₀ Cj j₀ D₀ : ℕ}
    (hL : 1 ≤ L) (hm1 : 1 ≤ m) (hE₀ : E₀ = 2 ^ (6 * L + 6) + 8) (hCj : Cj = 2 * E₀ + 8)
    (hj0_def : j₀ = Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2))
    (hD0_def : D₀ = m / (25 * L)) (hj0_ge12 : 12 ≤ j₀) (h25Lm : 400 * L ≤ m)
    (hlog2 : (0 : ℝ) < Real.log 2) (hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2) (hlog2_le1 : Real.log 2 ≤ 1)
    (hM_lg : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 48 ≤ (m : ℝ))
    (h400Cj : (400 * L * Cj) ^ 2 ≤ m) (hCj48 : (4 * Cj + 8) ^ 48 ≤ m)
    (hj0_le_log : (j₀ : ℝ) + 1 ≤ (Cj : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ))
    (hj0_le_m : j₀ ≤ m) :
    (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ) ∧
    ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hj0p : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
  have hlg1 : (1 : ℝ) ≤ ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 (m + 2) + 1)
  have hm_half_sq : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
  have hm_q_sq : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
  have hCj_le : (400 * (L : ℝ) * (Cj : ℝ)) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (400 * (L : ℝ) * (Cj : ℝ)) ^ 2 ≤ (m : ℝ) := by exact_mod_cast h400Cj
    nlinarith [Real.rpow_nonneg hm_pos.le (1 / 2 : ℝ)]
  have hCj_q : (Cj : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Cj : ℝ) ^ 4 ≤ (m : ℝ) := by
      have hnat : Cj ^ 4 ≤ (4 * Cj + 8) ^ 48 :=
        (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by decide))
      exact_mod_cast hnat.trans hCj48
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at this
  have hlg2_q : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 8 ≤ (m : ℝ) :=
      (pow_le_pow_right₀ hlg1 (by decide : 8 ≤ 48)).trans hM_lg
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (8 : ℕ) * (1 / 4 : ℝ) = 2 by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h2half : (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ)) ≤ 2 := by
    rw [show 1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ) = (1 / 2 : ℝ) by field_simp [hj0p.ne']]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  have hexp_le : Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ Real.exp (2 * (j₀ : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hD0_ge : (m : ℝ) / (30 * (L : ℝ)) ≤ (D₀ : ℝ) := by
    have : m ≤ D₀ * (30 * L) := by
      have hdm : 25 * L * D₀ + m % (25 * L) = m := by rw [hD0_def]; exact Nat.div_add_mod m (25 * L)
      have hrm : m % (25 * L) < 25 * L := Nat.mod_lt m (by omega)
      have hD1 : 16 ≤ D₀ := by rw [hD0_def]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      nlinarith only [hdm, hrm, hD1, hL]
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast this
  have harg : (m : ℝ) / (60 * (L : ℝ) * (j₀ : ℝ)) ≥ 4 * (j₀ : ℝ) + 2 * Real.log (m : ℝ) := by
    have hj0sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (Cj : ℝ) ^ 2 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hj0_le_log 2; simpa [mul_pow] using this
    have h1 : 4 * (j₀ : ℝ) + 2 * Real.log (m : ℝ) ≤ 6 * ((j₀ : ℝ) + 1) := by
      have : Real.log (m : ℝ) ≤ (j₀ : ℝ) := by
        have hce : (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ (j₀ : ℝ) := by rw [hj0_def]; exact Nat.le_ceil _
        have hE1 : (1 : ℝ) ≤ (E₀ : ℝ) := by rw [hE₀]; exact_mod_cast (by have := Nat.one_le_two_pow (n := 6 * L + 6); omega : 1 ≤ 2 ^ (6 * L + 6) + 8)
        have h2 := (div_le_iff₀ hlog2).mp hce
        have hnn := Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
        nlinarith only [h2, hE1, hnn, hlog2_le1]
      linarith only [this]
    have h2 : 60 * (L : ℝ) * (j₀ : ℝ) * (6 * ((j₀ : ℝ) + 1)) ≤ 360 * (L : ℝ) * ((j₀ : ℝ) + 1) ^ 2 := by
      have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith only [hLnn, hj0p]
    have h3 : (360 * (L : ℝ) * (Cj : ℝ)) * ((Cj : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2) ≤ (m : ℝ) := by
      have hA : 360 * (L : ℝ) * (Cj : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
        have hLCj : (0 : ℝ) ≤ (L : ℝ) * (Cj : ℝ) := by positivity
        linarith only [hCj_le, hLCj]
      have hB : (Cj : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
        (mul_le_mul hCj_q hlg2_q (by positivity) (by positivity)).trans_eq hm_q_sq
      exact (mul_le_mul hA hB (by positivity) (by positivity)).trans_eq hm_half_sq
    have hprod : 60 * (L : ℝ) * (j₀ : ℝ) * (4 * (j₀ : ℝ) + 2 * Real.log (m : ℝ)) ≤ (m : ℝ) := by
      have h4 : 360 * (L : ℝ) * ((j₀ : ℝ) + 1) ^ 2 ≤ (360 * (L : ℝ) * (Cj : ℝ)) * ((Cj : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2) :=
        (mul_le_mul_of_nonneg_left hj0sq (by positivity : (0 : ℝ) ≤ 360 * (L : ℝ))).trans_eq (by ring)
      have h0 : 60 * (L : ℝ) * (j₀ : ℝ) * (4 * (j₀ : ℝ) + 2 * Real.log (m : ℝ)) ≤ 60 * (L : ℝ) * (j₀ : ℝ) * (6 * ((j₀ : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith only [h0, h2, h4, h3]
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    linarith only [hprod]
  refine ⟨?_, ?_⟩
  · calc (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ)))
        ≤ Real.exp (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ) * Real.log 2) * Real.exp (2 * (j₀ : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = Real.exp (2 * (j₀ : ℝ) - (D₀ : ℝ) * Real.log 2 / (2 * (j₀ : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-Real.log (m : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (D₀ : ℝ) * Real.log 2 / (2 * (j₀ : ℝ)) ≥ (m : ℝ) / (120 * (L : ℝ) * (j₀ : ℝ)) := by
            rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
            have hD := (div_le_iff₀ (by positivity)).mp hD0_ge
            have h12 : (m : ℝ) * (2 * (j₀ : ℝ)) ≤ (D₀ : ℝ) * (30 * (L : ℝ)) * (2 * (j₀ : ℝ)) :=
              mul_le_mul_of_nonneg_right hD (by positivity)
            have h13 : (D₀ : ℝ) * (30 * (L : ℝ)) * (2 * (j₀ : ℝ)) ≤ (D₀ : ℝ) * Real.log 2 * (120 * (L : ℝ) * (j₀ : ℝ)) := by
              have hnn : (0 : ℝ) ≤ (D₀ : ℝ) * (L : ℝ) * (j₀ : ℝ) := by positivity
              nlinarith only [hlog2_ge, hnn]
            linarith only [h12, h13]
          have h2 : (m : ℝ) / (60 * (L : ℝ) * (j₀ : ℝ)) = 2 * ((m : ℝ) / (120 * (L : ℝ) * (j₀ : ℝ))) := by ring
          linarith only [harg, h1, h2]
      _ = 1 / (m : ℝ) := by rw [Real.exp_neg, Real.exp_log hm_pos, one_div]
  · have hjl : Nat.log 2 (j₀ + 2) + 1 ≤ Nat.log 2 (m + 2) + 1 := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have h1 : ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 ≤ ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 20 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hjl) 20
    have h2 : ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (Cj : ℝ) ^ 2 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hj0_le_log 2; push_cast at this ⊢; simpa [mul_pow] using this
    have hCj2 : (Cj : ℝ) ^ 2 ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hCj_q 2).trans_eq (by rw [sq, hm_q_sq])
    have hlg22 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 22 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      have h1' : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 44 ≤ (m : ℝ) := (pow_le_pow_right₀ hlg1 (by decide : 44 ≤ 48)).trans hM_lg
      have := Real.rpow_le_rpow (by positivity) h1' (by positivity : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (44 : ℕ) * (1 / 2 : ℝ) = 22 by norm_num,
        show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    calc _ ≤ ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 20 * ((Cj : ℝ) ^ 2 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (Cj : ℝ) ^ 2 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 22 := by ring
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul hCj2 hlg22 (by positivity) (by positivity)
      _ = (m : ℝ) := hm_half_sq

/-- Explicit large-`m` threshold bundle for AP Chowla (`E₀ = 2^{6L+6} + 8`). -/
theorem ap_exists_large_m_params (L D_bad H_max : ℕ) (hL : 1 ≤ L) :
    let E₀ : ℕ := 2 ^ (6 * L + 6) + 8
    ∃ M₀ : ℕ, 400 * L + 400 + 4 * H_max + 40 * D_bad ≤ M₀ ∧
      ∀ m : ℕ, M₀ ≤ m →
        let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2)
        let hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)
        let D₀ := m / (25 * L)
        32 * (7 * L + 5) ≤ j₀ ∧ j₀ + hstar ≤ D₀ ∧ (2 * L + 1) * j₀ ≤ m / 20 ∧
        D_bad + L * hstar + L * D₀ ≤ m / 12 ∧
        (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 ∧
        (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ) ∧
        (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
  intro E₀
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h2e : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos _) h2e; rwa [Real.log_exp] at this
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
  obtain ⟨M_gap, _, hM_gap⟩ := exists_pow_le_exp_linear E₀ (c := Real.log 2 / 25) (by positivity)
  obtain ⟨M_lg, _, hM_lg⟩ := nat_log_pow_le_m 48
  let Cj : ℕ := 2 * E₀ + 8
  let M_cut : ℕ := max M_gap (max M_lg (max (400 * L + 400 + 4 * H_max + 40 * D_bad)
    (max (2 ^ 12) (max ((400 * L * Cj) ^ 2 + 1000) ((4 * Cj + 8) ^ 48 + 1000)))))
  refine ⟨M_cut, le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), fun m hm => ?_⟩
  have hm_gap : M_gap ≤ m := le_trans (le_max_left _ _) hm
  have hm_lg : M_lg ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_lin : 400 * L + 400 + 4 * H_max + 40 * D_bad ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hm_212 : 2 ^ 12 ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hm
  have hm_400Cj : (400 * L * Cj) ^ 2 + 1000 ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hm
  have hm_Cj48 : (4 * Cj + 8) ^ 48 + 1000 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hm
  intro j₀ hstar D₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1R
  have hlogm_le : Real.log (m : ℝ) ≤ ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
    have hlt : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 (m + 2) + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2); exact_mod_cast (by omega : m < 2 ^ (Nat.log 2 (m + 2) + 1))
    have h1 := Real.log_le_log hm_pos hlt.le; rw [Real.log_pow] at h1
    nlinarith only [h1, hlog2_le1, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (m + 2) + 1)]
  have hlg1 : (1 : ℝ) ≤ ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 (m + 2) + 1)
  have hj0_le_log : (j₀ : ℝ) + 1 ≤ (Cj : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
    have h1 : (j₀ : ℝ) < (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ 2 * (E₀ : ℝ) * Real.log (m : ℝ) := by
      rw [div_le_iff₀ hlog2]; nlinarith only [hlog2_ge, show (0 : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) by positivity]
    have h3 : 2 * (E₀ : ℝ) * Real.log (m : ℝ) ≤ 2 * (E₀ : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogm_le (by positivity)
    have hCjR : (Cj : ℝ) = 2 * (E₀ : ℝ) + 8 := by dsimp only [Cj]; push_cast; ring
    rw [hCjR]; nlinarith only [h1, h2, h3, hlg1]
  have hhs_le_log : (hstar : ℝ) ≤ 16 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
    have h1 : (Nat.ceil (Real.log (m : ℝ) / Real.log 2) : ℝ) < Real.log (m : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log (m : ℝ) / Real.log 2 ≤ 2 * Real.log (m : ℝ) := by rw [div_le_iff₀ hlog2]; nlinarith only [hlog2_ge, hlogm_nn]
    have hhsR : (hstar : ℝ) = 4 * ((Nat.ceil (Real.log (m : ℝ) / Real.log 2) : ℝ) + 1) := by dsimp only [hstar]; push_cast; ring
    rw [hhsR]; nlinarith only [h1, h2, hlogm_le, hlg1]
  have hlg_le_r2 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) :=
      (pow_le_pow_right₀ hlg1 (by decide : 2 ≤ 48)).trans (hM_lg m hm_lg)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at this
  have hm_half_sq : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
  have hCj_le : (400 * (L : ℝ) * (Cj : ℝ)) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (400 * (L : ℝ) * (Cj : ℝ)) ^ 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : (400 * L * Cj) ^ 2 ≤ m)
    nlinarith only [h1, hm_half_sq, Real.rpow_nonneg hm_pos.le (1 / 2 : ℝ), show (0 : ℝ) ≤ 400 * (L : ℝ) * (Cj : ℝ) by positivity]
  have hj0_nat : 400 * L * (j₀ + 1) ≤ m := by
    have h1 := (mul_le_mul hCj_le hlg_le_r2 (by positivity) (by positivity)).trans_eq hm_half_sq
    have h2 := mul_le_mul_of_nonneg_left hj0_le_log (by positivity : (0 : ℝ) ≤ 400 * (L : ℝ))
    exact_mod_cast (by push_cast; linarith only [h1, h2] : ((400 * L * (j₀ + 1) : ℕ) : ℝ) ≤ (m : ℝ))
  have hhs_nat : 400 * L * hstar ≤ m := by
    have hCj16 : (16 : ℝ) ≤ (Cj : ℝ) := by
      have : 16 ≤ Cj := by dsimp only [Cj, E₀]; have := Nat.one_le_two_pow (n := 6 * L + 6); omega
      exact_mod_cast this
    have h1 := (mul_le_mul hCj_le hlg_le_r2 (by positivity) (by positivity)).trans_eq hm_half_sq
    have h2 := mul_le_mul_of_nonneg_left (show (hstar : ℝ) ≤ (Cj : ℝ) * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) by nlinarith only [hhs_le_log, hCj16, hlg1])
      (by positivity : (0 : ℝ) ≤ 400 * (L : ℝ))
    exact_mod_cast (by push_cast; linarith only [h1, h2] : ((400 * L * hstar : ℕ) : ℝ) ≤ (m : ℝ))
  have hj0_ge : 32 * (7 * L + 5) ≤ j₀ := by
    have hlogm : 12 * Real.log 2 ≤ Real.log (m : ℝ) := by
      have h212 : ((2 ^ 12 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_212
      have := Real.log_le_log (by positivity) h212; rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
    have hE_big : 32 * (7 * L + 5) ≤ 12 * E₀ := by
      have h2L : L ≤ 2 ^ L := (Nat.lt_two_pow_self (n := L)).le
      have hpow : 64 * 2 ^ L ≤ 2 ^ (6 * L + 6) := by
        rw [show 6 * L + 6 = 6 + 6 * L by omega, pow_add]; exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) (by omega))
      dsimp only [E₀]; omega
    have hle : ((32 * (7 * L + 5) : ℕ) : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; have hER : ((32 * (7 * L + 5) : ℕ) : ℝ) ≤ 12 * (E₀ : ℝ) := by exact_mod_cast hE_big
      have h1 := mul_le_mul_of_nonneg_right hER hlog2.le
      have h2 := mul_le_mul_of_nonneg_left hlogm (Nat.cast_nonneg E₀)
      linarith only [h1, h2]
    exact_mod_cast (hle.trans (Nat.le_ceil _))
  have h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hm_pos]
    refine Real.exp_le_exp.mpr ?_; have hmul := (div_le_iff₀ hlog2).mp (Nat.le_ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2))
    push_cast; nlinarith only [hmul]
  have h2hs : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), one_div,
      show ((m : ℝ) ^ 2)⁻¹ = Real.exp (-(Real.log (m : ℝ) * 2)) by
        rw [Real.exp_neg, Real.exp_mul, Real.exp_log hm_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    refine Real.exp_le_exp.mpr ?_; have hmul := (div_le_iff₀ hlog2).mp (Nat.le_ceil (Real.log (m : ℝ) / Real.log 2))
    have hhsR : (hstar : ℝ) = 4 * ((Nat.ceil (Real.log (m : ℝ) / Real.log 2) : ℝ) + 1) := by dsimp only [hstar]; push_cast; ring
    rw [hhsR]; nlinarith only [hmul, hlog2]
  have h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (by positivity) ((hM_gap m hm_gap).trans ?_)
    rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have : (m : ℝ) / 25 ≤ ((m / 20 : ℕ) : ℝ) := by
      have hR : (m : ℝ) ≤ ((m / 20 : ℕ) : ℝ) * 25 := by exact_mod_cast (by omega : m ≤ (m / 20) * 25)
      linarith only [hR]
    nlinarith only [this, hlog2]
  have hj0_le_m : j₀ ≤ m := by
    have : 400 * (j₀ + 1) ≤ m := le_trans (Nat.mul_le_mul_right _ (by omega : 400 ≤ 400 * L)) hj0_nat
    omega
  have hm1_nat : 1 ≤ m := by omega
  have hj0_12 : 12 ≤ j₀ := by omega
  have h400L_m : 400 * L ≤ m := by omega
  have h400Cj_m : (400 * L * Cj) ^ 2 ≤ m := Nat.le_of_add_right_le hm_400Cj
  have hCj48_m : (4 * Cj + 8) ^ 48 ≤ m := Nat.le_of_add_right_le hm_Cj48
  have ⟨hrk, hlog20⟩ := ap_params_rankin_and_log hL hm1_nat rfl rfl rfl rfl hj0_12 h400L_m
    hlog2 hlog2_ge hlog2_le1 (hM_lg m hm_lg) h400Cj_m hCj48_m hj0_le_log hj0_le_m
  have hD0_le : L * D₀ ≤ m / 25 := by
    have h1 : 25 * (L * (m / (25 * L))) = (25 * L) * (m / (25 * L)) := by ring
    have h2 := Nat.mul_div_le m (25 * L); dsimp only [D₀]; omega
  refine ⟨hj0_ge, ?_, ?_, ?_, h2j0, h2hs, hrk, h2gap, hlog20⟩
  · have h1 : 25 * L * (j₀ + hstar) ≤ m := by
      have h2 : 400 * L * (j₀ + hstar) ≤ 2 * m := by nlinarith only [hj0_nat, hhs_nat]
      nlinarith only [h2]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [h1])
  · have h1 : 20 * ((2 * L + 1) * j₀) ≤ m := by
      have h2 : 2 * L + 1 ≤ 3 * L := by omega
      have h3 : (2 * L + 1) * j₀ ≤ 3 * L * j₀ := Nat.mul_le_mul_right j₀ h2
      nlinarith only [h3, hj0_nat]
    omega
  · have h1 : L * hstar ≤ m / 400 := by
      have : 400 * (L * hstar) ≤ m := by linarith only [hhs_nat]
      omega
    have h2 : D_bad ≤ m / 40 := by omega
    omega

/-! ## §3. AP Regime 0, 1, 4b-i, and 2 Densities -/

private theorem irredSupp_quot_of_deg_gt_S {S c G P : (ZMod 2)[X]} (hSm : S.Monic)
    (hM0 : c + S * G ≠ 0) (hP : P ∈ irredSupp (c + S * G)) (hgt : S.natDegree < P.natDegree) :
    P ∈ irredSupp ((c + S * G) /ₘ EuclideanDomain.gcd (c + S * G) S) := by
  set g := EuclideanDomain.gcd (c + S * G) S
  have hg0 : g ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgm : g.Monic := monic_of_ne_zero hg0
  have hfac : c + S * G = g * ((c + S * G) /ₘ g) := by
    have hd := Polynomial.modByMonic_add_div (c + S * G) g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_left _ _), zero_add] at hd; exact hd.symm
  have hq0 : (c + S * G) /ₘ g ≠ 0 := fun h0 => hM0 (by rw [hfac, h0, mul_zero])
  have hPr := prime_of_mem_irredSupp hP
  have hPdvd : P ∣ g * ((c + S * G) /ₘ g) := hfac ▸ (dvd_iff_mult_pos hPr hM0).mpr (mult_pos_of_mem_irredSupp hP)
  rcases hPr.dvd_or_dvd hPdvd with hPg | hPq
  · exfalso; have h1 := Polynomial.natDegree_le_of_dvd (dvd_trans hPg (EuclideanDomain.gcd_dvd_right _ _)) hSm.ne_zero; omega
  · exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hq0).mp hPq))

private theorem irredSupp_quot_subset {S c G : (ZMod 2)[X]} (hSm : S.Monic) (hM0 : c + S * G ≠ 0) :
    irredSupp ((c + S * G) /ₘ EuclideanDomain.gcd (c + S * G) S) ⊆ irredSupp (c + S * G) := fun P hP => by
  set g := EuclideanDomain.gcd (c + S * G) S
  have hg0 : g ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgm : g.Monic := monic_of_ne_zero hg0
  have hfac : c + S * G = g * ((c + S * G) /ₘ g) := by
    have hd := Polynomial.modByMonic_add_div (c + S * G) g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_left _ _), zero_add] at hd; exact hd.symm
  have hq0 : (c + S * G) /ₘ g ≠ 0 := fun h0 => hM0 (by rw [hfac, h0, mul_zero])
  have hPr := prime_of_mem_irredSupp hP
  exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hM0).mp
    (hfac ▸ dvd_mul_of_dvd_right ((dvd_iff_mult_pos hPr hq0).mpr (mult_pos_of_mem_irredSupp hP)) g)))

theorem ap_regime0_density {L m dG j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {S a₁ : (ZMod 2)[X]}
    (hSm : S.Monic) (hj0p : 1 ≤ j₀) (hhs : hstar + S.natDegree ≤ dG) (hD0 : D₀ + j₀ ≤ dG)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (h2hs : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk : (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) *
        Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (hm1 : 1 ≤ m) :
    let U0 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      ∃ v ∈ fibreShifts h,
        hstar < (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ∨
        D₀ < (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree)
    (U0.card : ℝ) / (2 : ℝ) ^ dG ≤
      (L : ℝ) * (2 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 + 1) / (m : ℝ) := by
  intro U0
  set Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hcov : U0 ⊆ (fibreShifts h).biUnion (fun v =>
      ((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        hstar < (sqfullPart ((a₁ + v + S * G.1) /ₘ EuclideanDomain.gcd (a₁ + v + S * G.1) S)).natDegree)) ∪
      ((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        D₀ < (j0SmoothSqf j₀ ((a₁ + v + S * G.1) /ₘ EuclideanDomain.gcd (a₁ + v + S * G.1) S)).natDegree))) := fun G hG => by
    obtain ⟨v, hv, hdisj⟩ : ∃ v ∈ fibreShifts h,
        hstar < (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ∨
        D₀ < (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree := by
      simpa only [U0, Finset.mem_filter, Finset.mem_univ, true_and] using hG
    have heq : a₁ + S * G.1 + v = a₁ + v + S * G.1 := by ring
    rw [heq] at hdisj
    refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    rcases hdisj with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hnat := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_union_le _ _)))
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at hR
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2_inv : 1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos (by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1; nlinarith only [h1, hm_pos])
  have hperv : ∀ v ∈ fibreShifts h,
      ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
          hstar < (sqfullPart ((a₁ + v + S * G.1) /ₘ EuclideanDomain.gcd (a₁ + v + S * G.1) S)).natDegree)).card : ℝ) / (2 : ℝ) ^ dG) +
      ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
          D₀ < (j0SmoothSqf j₀ ((a₁ + v + S * G.1) /ₘ EuclideanDomain.gcd (a₁ + v + S * G.1) S)).natDegree)).card : ℝ) / (2 : ℝ) ^ dG) ≤
      (2 * Csqf ^ 2 + 1) / (m : ℝ) := fun v hv => by
    obtain ⟨hS'm, hcop, hS'le, hc'lt, hqeq⟩ := ap_quot_shift_props hSm (by omega : 1 ≤ dG) (hlt v hv)
    have hsq := ap_sqfull_tail (dG := dG) (hstar := hstar) hS'm hcop hc'lt (by omega)
    have hsm := ap_j0Smooth_tail (dG := dG) (j₀ := j₀) (D₀ := D₀) hS'm hcop hc'lt hD0
      (show (0 : ℝ) < 1 / (2 * (j₀ : ℝ)) by positivity)
    simp_rw [hqeq]
    have h1 : 2 * Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 2 * Csqf ^ 2 * (1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (h2hs.trans hm2_inv) (by positivity)
    have h2 : (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ) := hrk
    have h3 : (2 * Csqf ^ 2 + 1) / (m : ℝ) = 2 * Csqf ^ 2 * (1 / (m : ℝ)) + 1 / (m : ℝ) := by ring
    linarith
  calc (U0.card : ℝ) / (2 : ℝ) ^ dG
      ≤ (∑ v ∈ fibreShifts h,
          (((((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
            hstar < (sqfullPart ((a₁ + v + S * G.1) /ₘ EuclideanDomain.gcd (a₁ + v + S * G.1) S)).natDegree)).card : ℝ) / (2 : ℝ) ^ dG) +
          ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
            D₀ < (j0SmoothSqf j₀ ((a₁ + v + S * G.1) /ₘ EuclideanDomain.gcd (a₁ + v + S * G.1) S)).natDegree)).card : ℝ) / (2 : ℝ) ^ dG))) := by
        exact (div_le_div_of_nonneg_right hR (by positivity)).trans_eq (by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => add_div _ _ _))
    _ ≤ ∑ _v ∈ fibreShifts h, (2 * Csqf ^ 2 + 1) / (m : ℝ) := Finset.sum_le_sum hperv
    _ = ((fibreShifts h).card : ℝ) * ((2 * Csqf ^ 2 + 1) / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * ((2 * Csqf ^ 2 + 1) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
    _ = _ := by ring

theorem ap_regime1_and_4bi_density {L m dG mAP K : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn a₁ v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hSm : S.Monic) (hv₀ : v₀ ∈ fibreShifts h)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (hS_le_Q : S.natDegree ≤ Qfn.natDegree) (hm100 : 100 * L + 100 ≤ m)
    (hmAP_lo : 7 * m / 10 ≤ mAP) (hmAP_le : mAP ≤ dG + 1) (hd_le : S.natDegree + dG ≤ m)
    (hQfn_le : 100 * L * Qfn.natDegree ≤ m) (hK_le : 20 * K ≤ m) (hK1 : 1 ≤ K)
    (hdG_gap : dG + S.natDegree - mAP ≤ 2 * K + Qfn.natDegree) :
    let U1 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      ∃ v ∈ fibreShifts h, ∃ P ∈ irredSupp (a₁ + S * G.1 + v), mAP ≤ P.natDegree)
    let U4bi := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      ∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
        P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
        P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧
        mAP ≤ P₁.natDegree + P₂.natDegree)
    (U1.card : ℝ) / (2 : ℝ) ^ dG ≤ 20000 * (L : ℝ) * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) ∧
    (U4bi.card : ℝ) / (2 : ℝ) ^ dG ≤ 40000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) := by
  intro U1 U4bi
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hQ1 : (1 : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  refine ⟨?_, ?_⟩
  · let A1 : (ZMod 2)[X] → Finset (MonicDeg dG) := fun v =>
      (Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (a₁ + v + S * G.1), mAP ≤ P.natDegree)
    have hcov : U1 ⊆ (fibreShifts h).biUnion A1 := fun G hG => by
      obtain ⟨v, hv, P, hP, hge⟩ : ∃ v ∈ fibreShifts h, ∃ P ∈ irredSupp (a₁ + S * G.1 + v), mAP ≤ P.natDegree := by
        simpa only [U1, Finset.mem_filter, Finset.mem_univ, true_and] using hG
      rw [show a₁ + S * G.1 + v = a₁ + v + S * G.1 by ring] at hP
      exact Finset.mem_biUnion.mpr ⟨v, hv, by dsimp only [A1]; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P, hP, hge⟩⟩
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hR : (U1.card : ℝ) ≤ ∑ v ∈ fibreShifts h, ((A1 v).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat; rwa [Nat.cast_sum] at this
    have hperv : ∀ v ∈ fibreShifts h, ((A1 v).card : ℝ) / (2 : ℝ) ^ dG ≤
        20000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) := fun v hv => by
      obtain ⟨hS'm, hcop, hS'le, hc'lt, hqeq⟩ := ap_quot_shift_props hSm (by omega : 1 ≤ dG) (hlt v hv)
      set c' := (a₁ + v) /ₘ EuclideanDomain.gcd (a₁ + v) S
      set S' := S /ₘ EuclideanDomain.gcd (a₁ + v) S
      by_cases hAle : mAP ≤ dG + S'.natDegree
      · have h1 : ((A1 v).card : ℝ) / (2 : ℝ) ^ dG ≤
            (3072 * ((S'.natDegree + 1 : ℕ) : ℝ) + 6 * ((dG + S'.natDegree - mAP + 1 : ℕ) : ℝ)) /
              ((min ((dG - (dG + S'.natDegree - mAP)) / 2) (mAP - 1) + 1 : ℕ) : ℝ) := by
          refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
            (ap_prime_ge_density_le (dG := dG) (A := mAP) hS'm hcop hc'lt (by omega) hAle (by omega))
          refine Nat.cast_le.mpr (Finset.card_le_card (fun G hG => ?_))
          obtain ⟨P, hP, hge⟩ : ∃ P ∈ irredSupp (a₁ + v + S * G.1), mAP ≤ P.natDegree := by
            simpa only [A1, Finset.mem_filter, Finset.mem_univ, true_and] using hG
          have hPq : P ∈ irredSupp (c' + S' * G.1) := by
            rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S hSm (ap_monic_deg_of_lt hSm (hlt v hv) G).1.ne_zero hP (by omega)
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P, hPq, hge⟩
        set Bmax := dG + S'.natDegree - mAP
        set z := min ((dG - Bmax) / 2) (mAP - 1)
        have hz_ge : (m : ℝ) / 5 ≤ ((z + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]; exact_mod_cast (by dsimp only [z, Bmax]; omega : m ≤ (z + 1) * 5)
        have hnum : 3072 * ((S'.natDegree + 1 : ℕ) : ℝ) + 6 * ((Bmax + 1 : ℕ) : ℝ) ≤ 4000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ)) := by
          have h1' : ((S'.natDegree + 1 : ℕ) : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S'.natDegree + 1 ≤ Qfn.natDegree + 1)
          have h2' : ((Bmax + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) + ((Qfn.natDegree + 1 : ℕ) : ℝ) := by
            have : Bmax + 1 ≤ 2 * K + (Qfn.natDegree + 1) := by dsimp only [Bmax]; omega
            exact_mod_cast this
          nlinarith only [h1', h2', hQ1, hK1R]
        refine h1.trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos z) hm_pos]
        have h5 : (4000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ))) * (m : ℝ) =
            (20000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ))) * ((m : ℝ) / 5) := by ring
        nlinarith only [hnum, hz_ge, h5, hm_pos, show (0 : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) by positivity]
      · have hemp : A1 v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro G hG
          obtain ⟨P, hP, hge⟩ : ∃ P ∈ irredSupp (a₁ + v + S * G.1), mAP ≤ P.natDegree := by
            simpa only [A1, Finset.mem_filter, Finset.mem_univ, true_and] using hG
          have hPq : P ∈ irredSupp (c' + S' * G.1) := by
            rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S hSm (ap_monic_deg_of_lt hSm (hlt v hv) G).1.ne_zero hP (by omega)
          have hMd := ap_monic_deg_of_lt hS'm hc'lt G
          have hle := Polynomial.natDegree_le_of_dvd ((dvd_iff_mult_pos (prime_of_mem_irredSupp hPq) hMd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hPq)) hMd.1.ne_zero
          rw [hMd.2] at hle; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    calc (U1.card : ℝ) / (2 : ℝ) ^ dG
        ≤ ∑ v ∈ fibreShifts h, ((A1 v).card : ℝ) / (2 : ℝ) ^ dG := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hR (by positivity)
      _ ≤ ∑ _v ∈ fibreShifts h, 20000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) := Finset.sum_le_sum hperv
      _ = ((fibreShifts h).card : ℝ) * (20000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (20000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
      _ = _ := by ring
  · obtain ⟨hS'm, hcop, hS'le, hc'lt, hqeq⟩ := ap_quot_shift_props hSm (by omega : 1 ≤ dG) (hlt v₀ hv₀)
    set c' := (a₁ + v₀) /ₘ EuclideanDomain.gcd (a₁ + v₀) S
    set S' := S /ₘ EuclideanDomain.gcd (a₁ + v₀) S
    have h1 : (U4bi.card : ℝ) / (2 : ℝ) ^ dG ≤
        ((dG + 1 - mAP : ℕ) : ℝ) * (dG : ℝ) / ((mAP / 3 : ℕ) : ℝ) ^ 2 +
          3078 * ((S'.natDegree + 1 : ℕ) : ℝ) / (((mAP / 8 : ℕ) + 1 : ℕ) : ℝ) := by
      refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
        (ap_two_primes_sum_ge_le (dG := dG) (mAP := mAP) hS'm hcop hc'lt (by omega) hmAP_le (by omega))
      refine Nat.cast_le.mpr (Finset.card_le_card (fun G hG => ?_))
      obtain ⟨P₁, h1, P₂, h2, hne, ha, hb, hc1, hc2, hsum⟩ : ∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
          P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
          P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ mAP ≤ P₁.natDegree + P₂.natDegree := by
        simpa only [U4bi, Finset.mem_filter, Finset.mem_univ, true_and] using hG
      have heq : a₁ + S * G.1 + v₀ = a₁ + v₀ + S * G.1 := by ring
      rw [heq] at h1 h2
      have hM0 := (ap_monic_deg_of_lt hSm (hlt v₀ hv₀) G).1.ne_zero
      have h1q : P₁ ∈ irredSupp (c' + S' * G.1) := by rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S hSm hM0 h1 (by omega)
      have h2q : P₂ ∈ irredSupp (c' + S' * G.1) := by rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S hSm hM0 h2 (by omega)
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P₁, h1q, P₂, h2q, hne, ha, hb, hc1, hc2, hsum⟩
    have hA : ((dG + 1 - mAP : ℕ) : ℝ) * (dG : ℝ) / ((mAP / 3 : ℕ) : ℝ) ^ 2 ≤
        100 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) := by
      have hd1 : ((dG + 1 - mAP : ℕ) : ℝ) ≤ 2 * (K : ℝ) + ((Qfn.natDegree + 1 : ℕ) : ℝ) := by
        have : dG + 1 - mAP ≤ 2 * K + (Qfn.natDegree + 1) := by omega
        exact_mod_cast this
      have hdG_le : (dG : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : dG ≤ m)
      have hden : (m : ℝ) / 5 ≤ ((mAP / 3 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]; exact_mod_cast (by omega : m ≤ (mAP / 3) * 5)
      have hden2 : (m : ℝ) ^ 2 / 25 ≤ ((mAP / 3 : ℕ) : ℝ) ^ 2 := by nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast pow_pos (by omega : 0 < mAP / 3) 2) hm_pos]
      have hnum : ((dG + 1 - mAP : ℕ) : ℝ) * (dG : ℝ) ≤ 4 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ)) * (m : ℝ) := by
        have : ((dG + 1 - mAP : ℕ) : ℝ) ≤ 4 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ)) := by nlinarith
        exact mul_le_mul this hdG_le (Nat.cast_nonneg _) (by positivity)
      have h25 : 4 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ)) * (m : ℝ) * (m : ℝ) =
          100 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ)) * ((m : ℝ) ^ 2 / 25) := by ring
      nlinarith [show (0 : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) by positivity]
    have hB : 3078 * ((S'.natDegree + 1 : ℕ) : ℝ) / (((mAP / 8 : ℕ) + 1 : ℕ) : ℝ) ≤
        39000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) := by
      have hden : (m : ℝ) / 12 ≤ (((mAP / 8 : ℕ) + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]; exact_mod_cast (by omega : m ≤ (mAP / 8 + 1) * 12)
      rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos (mAP / 8)) hm_pos]
      have hS1 : ((S'.natDegree + 1 : ℕ) : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) := by
        have : ((S'.natDegree + 1 : ℕ) : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S'.natDegree + 1 ≤ Qfn.natDegree + 1)
        nlinarith
      nlinarith only [hden, hS1, hm_pos, show (0 : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) by positivity]
    linarith only [h1, hA, hB, show (0 : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ) by positivity]

theorem ap_regime2_density {L m dG mAP j₀ K : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn a₁ : (ZMod 2)[X]}
    (hSm : S.Monic) (hL : 1 ≤ L)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (hS_le_Q : S.natDegree ≤ Qfn.natDegree) (hm100 : 100 * L + 100 ≤ m)
    (hmAP_lo : 7 * m / 10 ≤ mAP) (hmAP_le : mAP ≤ dG + 1) (hd_le : S.natDegree + dG ≤ m)
    (hQfn_le : 100 * L * Qfn.natDegree ≤ m) (hK_le : 20 * K ≤ m) (hK1 : 1 ≤ K)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20) (hdG_gap : dG + S.natDegree - mAP ≤ 2 * K + Qfn.natDegree)
    (hlog20 : ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ)) :
    let V := fibreShifts h
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
    let U2 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
        (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP))
    (U2.card : ℝ) / (2 : ℝ) ^ dG ≤
      (4 * (L : ℝ) + 9 ^ 5 * 4096 * Creg2) * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := by
  intro V Creg2 U2
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hQ1 : (1 : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hCreg2_nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have _ := eulerFacSq_nonneg (p.1 + p.2); positivity)
  by_cases hj0Q : j₀ ≤ Qfn.natDegree
  · let A2 : (ZMod 2)[X] → Finset (MonicDeg dG) := fun v =>
      (Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (a₁ + v + S * G.1), mAP - j₀ ≤ P.natDegree ∧ P.natDegree < mAP)
    have hcov : U2 ⊆ V.biUnion A2 := fun G hG => by
      obtain ⟨v₁, hv1, _, _, _, ⟨P₁, hP1, h1, h2⟩, _⟩ : ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
          (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP) := by
        simpa only [U2, Finset.mem_filter, Finset.mem_univ, true_and] using hG
      rw [show a₁ + S * G.1 + v₁ = a₁ + v₁ + S * G.1 by ring] at hP1
      exact Finset.mem_biUnion.mpr ⟨v₁, hv1, by dsimp only [A2]; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P₁, hP1, h1, h2⟩⟩
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hR : (U2.card : ℝ) ≤ ∑ v ∈ V, ((A2 v).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat; rwa [Nat.cast_sum] at this
    have hperv : ∀ v ∈ V, ((A2 v).card : ℝ) / (2 : ℝ) ^ dG ≤ 4 * ((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) := fun v hv => by
      obtain ⟨hS'm, hcop, hS'le, hc'lt, hqeq⟩ := ap_quot_shift_props hSm (by omega : 1 ≤ dG) (hlt v hv)
      set c' := (a₁ + v) /ₘ EuclideanDomain.gcd (a₁ + v) S
      set S' := S /ₘ EuclideanDomain.gcd (a₁ + v) S
      have h1 : ((A2 v).card : ℝ) / (2 : ℝ) ^ dG ≤ 2 * (Qfn.natDegree : ℝ) / (mAP : ℝ) := by
        refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
          (ap_regime2_small_j0 (dG := dG) (mAP := mAP) (j₀ := j₀) (dQfn := Qfn.natDegree) hS'm hcop hc'lt hj0Q (by omega) hmAP_le (by omega))
        refine Nat.cast_le.mpr (Finset.card_le_card (fun G hG => ?_))
        obtain ⟨P, hP, h1, h2⟩ : ∃ P ∈ irredSupp (a₁ + v + S * G.1), mAP - j₀ ≤ P.natDegree ∧ P.natDegree < mAP := by
          simpa only [A2, Finset.mem_filter, Finset.mem_univ, true_and] using hG
        have hPq : P ∈ irredSupp (c' + S' * G.1) := by
          rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S hSm (ap_monic_deg_of_lt hSm (hlt v hv) G).1.ne_zero hP (by omega)
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P, hPq, h1, h2⟩
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < mAP)) hm_pos]
      have hmAP_ge : (m : ℝ) ≤ 2 * (mAP : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * mAP)
      have hQle : (Qfn.natDegree : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      nlinarith only [hmAP_ge, hQle, hm_pos, show (0 : ℝ) ≤ (Qfn.natDegree : ℝ) by positivity]
    calc (U2.card : ℝ) / (2 : ℝ) ^ dG
        ≤ ∑ v ∈ V, ((A2 v).card : ℝ) / (2 : ℝ) ^ dG := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hR (by positivity)
      _ ≤ ∑ _v ∈ V, 4 * ((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) := Finset.sum_le_sum hperv
      _ = (V.card : ℝ) * (4 * ((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (4 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ))) := by
          refine mul_le_mul (by exact_mod_cast fibreShifts_card_le h) ?_ (by positivity) (by positivity)
          rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ hm_pos.le
          have hsq : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK1R]
          nlinarith only [hQ1, hsq]
      _ ≤ _ := by
          have : 0 ≤ 9 ^ 5 * 4096 * Creg2 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := by positivity
          linarith only [this]
  · push Not at hj0Q
    set Bcap := dG + S.natDegree - (mAP - j₀)
    have hBcap_le : Bcap ≤ 2 * K + 2 * j₀ := by dsimp only [Bcap]; omega
    let B2 : (ZMod 2)[X] × (ZMod 2)[X] → Finset (MonicDeg dG) := fun p =>
      (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        (∃ P₁ ∈ irredSupp (a₁ + p.1 + S * G.1), dG + S.natDegree - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (a₁ + p.2 + S * G.1), dG + S.natDegree - Bcap ≤ P₂.natDegree))
    have hcov : U2 ⊆ ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).biUnion B2 := fun G hG => by
      obtain ⟨v₁, hv1, v₂, hv2, hne, ⟨P₁, hP1, h1, _⟩, ⟨P₂, hP2, h2, _⟩⟩ : ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
          (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP) := by
        simpa only [U2, Finset.mem_filter, Finset.mem_univ, true_and] using hG
      rw [show a₁ + S * G.1 + v₁ = a₁ + v₁ + S * G.1 by ring] at hP1
      rw [show a₁ + S * G.1 + v₂ = a₁ + v₂ + S * G.1 by ring] at hP2
      exact Finset.mem_biUnion.mpr ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1, hv2⟩, hne⟩,
        by dsimp only [B2]; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          ⟨⟨P₁, hP1, by dsimp only [Bcap]; omega⟩, ⟨P₂, hP2, by dsimp only [Bcap]; omega⟩⟩⟩
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hR : (U2.card : ℝ) ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2), ((B2 p).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat; rwa [Nat.cast_sum] at this
    have hS_eul : (eulerFacSq S) ^ 5 ≤ 9 ^ 5 * ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 := by
      have h1 := (eulerFacSq_le_log hSm.ne_zero).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (show ((Nat.log 2 (S.natDegree + 2) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) by
          exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) 4) (by norm_num))
      exact (pow_le_pow_left₀ (eulerFacSq_nonneg S) h1 5).trans_eq (by rw [mul_pow, ← pow_mul])
    have hB_sq : ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (K : ℝ) ^ 2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((Bcap + 1 : ℕ) : ℝ) ≤ 4 * (K : ℝ) * ((j₀ + 1 : ℕ) : ℝ) := by
        have hnat' : Bcap + 1 ≤ 2 * K + 2 * (j₀ + 1) := by omega
        have hR' : ((Bcap + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) + 2 * ((j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hnat'
        have hj1 : (1 : ℝ) ≤ ((j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j₀
        nlinarith only [hR', hK1R, hj1]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq (by ring)
    have hden_ge : (m : ℝ) / 16 ≤ (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
      exact_mod_cast (by omega : m ≤ ((dG - 2 * Bcap) / 4 - 1) * 16)
    have hden2 : (m : ℝ) ^ 2 / 256 ≤ (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hden_ge, hm_pos]
    have hfrac : (eulerFacSq S) ^ 5 * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 ≤
        9 ^ 5 * 4096 * ((K : ℝ) ^ 2 / (m : ℝ)) := by
      have hden_pos : (0 : ℝ) < (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hden2, pow_pos hm_pos 2]
      rw [mul_div_assoc', div_le_div_iff₀ hden_pos hm_pos]
      have hnum : (eulerFacSq S) ^ 5 * ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ 9 ^ 5 * 16 * (K : ℝ) ^ 2 * (m : ℝ) := by
        have h1 := mul_le_mul hS_eul hB_sq (sq_nonneg _) (by positivity)
        have h2 : (9 : ℝ) ^ 5 * ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * (16 * (K : ℝ) ^ 2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2) =
            9 ^ 5 * 16 * (K : ℝ) ^ 2 * (((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2) := by ring
        have h3 := mul_le_mul_of_nonneg_left hlog20 (show (0 : ℝ) ≤ 9 ^ 5 * 16 * (K : ℝ) ^ 2 by positivity)
        linarith only [h1, h2, h3]
      have h256 : 9 ^ 5 * 16 * (K : ℝ) ^ 2 * (m : ℝ) * (m : ℝ) = 9 ^ 5 * 4096 * (K : ℝ) ^ 2 * ((m : ℝ) ^ 2 / 256) := by ring
      have hnum_m := mul_le_mul_of_nonneg_right hnum hm_pos.le
      have hden_m := mul_le_mul_of_nonneg_left hden2 (show (0 : ℝ) ≤ 9 ^ 5 * 4096 * (K : ℝ) ^ 2 by positivity)
      linarith only [hnum_m, h256, hden_m]
    calc (U2.card : ℝ) / (2 : ℝ) ^ dG
        ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2), ((B2 p).card : ℝ) / (2 : ℝ) ^ dG := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hR (by positivity)
      _ ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
            (64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)) *
              ((eulerFacSq S) ^ 5 * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun p hp => by
            have hm := Finset.mem_filter.mp hp; have hpr := Finset.mem_product.mp hm.1
            refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
              ((ap_regime2_sameS_density (Bcap := Bcap) hSm (hlt p.1 hpr.1) (hlt p.2 hpr.2) hm.2 (by omega)).trans_eq (by ring))
            exact Nat.cast_le.mpr (Finset.card_le_card (fun G hG => by
              simpa only [B2, Finset.mem_filter, Finset.mem_univ, true_and] using hG)))
      _ = Creg2 * ((eulerFacSq S) ^ 5 * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ Creg2 * (9 ^ 5 * 4096 * ((K : ℝ) ^ 2 / (m : ℝ))) := mul_le_mul_of_nonneg_left hfrac hCreg2_nn
      _ ≤ 9 ^ 5 * 4096 * Creg2 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := by
          have : (K : ℝ) ^ 2 / (m : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith only [hQ1, sq_nonneg (K : ℝ)]) hm_pos.le
          have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 9 ^ 5 * 4096 * Creg2 by positivity); linarith only [this]
      _ ≤ _ := by
          have : 0 ≤ 4 * (L : ℝ) * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := by positivity
          linarith only [this]

/-! ## §4. AP Regime 3 & Regime 4 L¹ Bounds -/

private theorem ap_greedy_4a_target {H0 pmin : ℕ} {S1 : Finset (ZMod 2)[X]}
    (hS1_sum : (H0 + 1) / 2 ≤ ∑ P ∈ S1, P.natDegree)
    (hall_lt : ∀ P ∈ S1, P.natDegree < (H0 + 1) / 2)
    (h4a : (S1.filter (fun P => pmin < P.natDegree)).card ≤ 1) :
    ∃ T ⊆ S1, H0 ≤ 2 * (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ (H0 + 1) / 2 + pmin := by
  by_cases h1 : (S1.filter (fun P => pmin < P.natDegree)).Nonempty
  · obtain ⟨P₀, hP₀⟩ := h1
    have hP0S := (Finset.mem_filter.mp hP₀).1
    have hle_p : ∀ P ∈ S1.erase P₀, P.natDegree ≤ pmin := fun P hP => by
      by_contra hgt; push Not at hgt
      have hne := (Finset.mem_erase.mp hP).1
      have hP1 : P ∈ S1.filter (fun Q => pmin < Q.natDegree) := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hP).2, hgt⟩
      have hcard2 := Finset.one_lt_card.mpr ⟨P, hP1, P₀, hP₀, hne⟩; omega
    have hrest : ∀ A : Finset (ZMod 2)[X], A ⊆ S1.erase P₀ → (H0 + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ A, P.natDegree →
        ∃ U ⊆ A, (H0 + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ U, P.natDegree ∧ ∑ P ∈ U, P.natDegree ≤ (H0 + 1) / 2 - P₀.natDegree + pmin := by
      intro A; induction A using Finset.induction_on with
      | empty => intro _ hsum; exact ⟨∅, Subset.rfl, hsum, by simp⟩
      | @insert a s ha ih =>
        intro hsub hsum; rw [Finset.sum_insert ha] at hsum
        by_cases hs : (H0 + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ s, P.natDegree
        · obtain ⟨U, hUs, h1', h2'⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hs
          exact ⟨U, hUs.trans (Finset.subset_insert _ _), h1', h2'⟩
        · have hal := hle_p a (hsub (Finset.mem_insert_self _ _))
          exact ⟨insert a s, Subset.rfl, by rw [Finset.sum_insert ha]; exact hsum, by rw [Finset.sum_insert ha]; omega⟩
    have hsum_er : (H0 + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ S1.erase P₀, P.natDegree := by
      have := Finset.add_sum_erase S1 Polynomial.natDegree hP0S; omega
    obtain ⟨U, hUer, hU1, hU2⟩ := hrest (S1.erase P₀) Subset.rfl hsum_er
    have hP0nU : P₀ ∉ U := fun h => (Finset.mem_erase.mp (hUer h)).1 rfl
    have hP0lt := hall_lt P₀ hP0S
    refine ⟨insert P₀ U, Finset.insert_subset hP0S (hUer.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · rw [Finset.sum_insert hP0nU]; omega
    · rw [Finset.sum_insert hP0nU]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    have hle_p : ∀ P ∈ S1, P.natDegree ≤ pmin := fun P hP => by
      by_contra hgt; push Not at hgt
      have : P ∈ S1.filter (fun Q => pmin < Q.natDegree) := Finset.mem_filter.mpr ⟨hP, hgt⟩
      rw [h1] at this; exact Finset.notMem_empty _ this
    have hrest : ∀ A : Finset (ZMod 2)[X], A ⊆ S1 → (H0 + 1) / 2 ≤ ∑ P ∈ A, P.natDegree →
        ∃ U ⊆ A, (H0 + 1) / 2 ≤ ∑ P ∈ U, P.natDegree ∧ ∑ P ∈ U, P.natDegree ≤ (H0 + 1) / 2 + pmin := by
      intro A; induction A using Finset.induction_on with
      | empty => intro _ hsum; exact ⟨∅, Subset.rfl, hsum, by simp⟩
      | @insert a s ha ih =>
        intro hsub hsum; rw [Finset.sum_insert ha] at hsum
        by_cases hs : (H0 + 1) / 2 ≤ ∑ P ∈ s, P.natDegree
        · obtain ⟨U, hUs, h1', h2'⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub) hs
          exact ⟨U, hUs.trans (Finset.subset_insert _ _), h1', h2'⟩
        · have hal := hle_p a (hsub (Finset.mem_insert_self _ _))
          exact ⟨insert a s, Subset.rfl, by rw [Finset.sum_insert ha]; exact hsum, by rw [Finset.sum_insert ha]; omega⟩
    obtain ⟨U, hU, hU1, hU2⟩ := hrest S1 Subset.rfl hS1_sum
    exact ⟨U, hU, by omega, hU2⟩

theorem ap_regime3_L1 {L m dG m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn a₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hSm : S.Monic) (hQfn : Qfn.Monic) (hS_le_Q : S.natDegree ≤ Qfn.natDegree)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (hm100 : 100 * L + 100 ≤ m) (hQfn_le : 100 * L * Qfn.natDegree ≤ m)
    (hd_le : S.natDegree + dG ≤ m) (hmb : 8 * m / 10 ≤ m_box) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hmAP_le : m_box - Qfn.natDegree ≤ dG + 1) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (avg : MonicDeg dG → ℝ)
    (hvdc : ∀ G : MonicDeg dG, ∀ Sp : APAdmissibleSplit h Qfn (a₁ + S * G.1) m_box j₀, avg G ≤ apSplitVdCRhs Sp) :
    let V := fibreShifts h
    let mAP := m_box - Qfn.natDegree
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
    let R3 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      (∀ v ∈ V, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
                (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀) ∧
      (∀ v ∈ V, ∀ P ∈ irredSupp (a₁ + S * G.1 + v), P.natDegree < mAP) ∧
      ¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
          (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP)) ∧
      ∃ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, (mAP + 1) / 2 ≤ P.natDegree)
    (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R3, avg G ≤ Ctail / (m : ℝ) + 4 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
  intro V mAP Ctail C3fac Ggeom R3
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have hLS : 100 * (L * S.natDegree) ≤ m := by
    have : L * S.natDegree ≤ L * Qfn.natDegree := Nat.mul_le_mul_left L hS_le_Q; nlinarith only [this, hQfn_le]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m14 : (2 : ℝ) ^ (-((mAP / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)) :=
    (zpow_le_zpow_right₀ (by norm_num) (by dsimp only [mAP]; omega)).trans h2gap
  have hpt : ∀ G ∈ R3, avg G ≤ Ctail / (m : ℝ) +
      ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (mAP / 2),
        if ∃ P ∈ irredSupp (a₁ + v + S * G.1), P.natDegree = mAP - r
        then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0 := fun G hG => by
    obtain ⟨hn0, hn1, hn2, P_ex, hP_ex, hd_ex⟩ :
        (∀ v ∈ V, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
                  (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀) ∧
        (∀ v ∈ V, ∀ P ∈ irredSupp (a₁ + S * G.1 + v), P.natDegree < mAP) ∧
        ¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
            (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
            (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP)) ∧
        ∃ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, (mAP + 1) / 2 ≤ P.natDegree := by
      simpa only [R3, Finset.mem_filter, Finset.mem_univ, true_and] using hG
    obtain ⟨P₀, hP₀, hP0_max⟩ := Finset.exists_max_image (apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀) Polynomial.natDegree ⟨P_ex, hP_ex⟩
    have hd1 : (mAP + 1) / 2 ≤ P₀.natDegree := le_trans hd_ex (hP0_max P_ex hP_ex)
    have hM_mon : ∀ v ∈ V, (a₁ + S * G.1 + v).Monic ∧ (a₁ + S * G.1 + v).natDegree = S.natDegree + dG := fun v hv => by
      rw [show a₁ + S * G.1 + v = a₁ + v + S * G.1 by ring]; exact ap_monic_deg_of_lt hSm (hlt v hv) G
    obtain ⟨v₀, hv₀, hP0v⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP₀).1
    have hP0_ir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP0v).1).1
    have hd2 : P₀.natDegree < mAP := hn1 v₀ hv₀ P₀ hP0_ir
    have hrest : ∀ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀ \ {P₀}, Qfn.natDegree + P.natDegree + j₀ ≤ m_box := fun P hP => by
      have hm := Finset.mem_sdiff.mp hP; have hne : P ≠ P₀ := Finset.notMem_singleton.mp hm.2
      have hP_le := hP0_max P hm.1
      by_cases hbig : mAP - j₀ ≤ P₀.natDegree
      · obtain ⟨v, hv, hPv⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm.1).1
        have hPir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hPv).1).1
        by_contra hgt; push Not at hgt
        by_cases hveq : v = v₀
        · subst hveq
          have hPr := prime_of_mem_irredSupp hPir; have hPr0 := prime_of_mem_irredSupp hP0_ir
          have hM0 := (hM_mon v hv).1.ne_zero
          have hcop : IsCoprime P P₀ := hPr.irreducible.coprime_iff_not_dvd.mpr (fun hd => hne (prime_dvd_prime_eq hPr hPr0 hd))
          have hdvd := hcop.mul_dvd ((dvd_iff_mult_pos hPr hM0).mpr (mult_pos_of_mem_irredSupp hPir))
            ((dvd_iff_mult_pos hPr0 hM0).mpr (mult_pos_of_mem_irredSupp hP0_ir))
          have hle := Polynomial.natDegree_le_of_dvd hdvd hM0
          rw [Polynomial.natDegree_mul hPr.ne_zero hPr0.ne_zero, (hM_mon v hv).2] at hle; dsimp only [mAP] at *; omega
        · exact hn2 ⟨v, hv, v₀, hv₀, hveq, ⟨P, hPir, by dsimp only [mAP] at *; omega, hn1 v hv P hPir⟩, ⟨P₀, hP0_ir, hbig, hd2⟩⟩
      · dsimp only [mAP] at *; omega
    have hRcap : 2 * ((badShiftPoly h).natDegree + 2 * S.natDegree + L * hstar + L * (D₀ + S.natDegree)) + Qfn.natDegree + 2 ≤ m_box := by
      rw [mul_add L D₀ S.natDegree]; omega
    let Sp := ap_buildSplitOfTarget h hSm hQfn (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
      hRcap (by omega) (T := {P₀}) (Finset.singleton_subset_iff.mpr hP₀)
      (by rw [Finset.sum_singleton]; dsimp only [mAP] at *; omega)
      (by rw [Finset.sum_singleton]; exact hd2) (by rw [Finset.sum_singleton]; dsimp only [mAP] at *; omega) hrest
    have hpack := ap_greedyBinPack_bounds (S := S) (d := S.natDegree + dG) hL hm100 hQfn_le hd_le hmb_gap hj0_cap hM_mon {P₀}
    have hRp := (apSmallBadMod_props h hSm (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2
    rw [mul_add L D₀ S.natDegree] at hRp
    have hQ1 : (irredSupp Sp.Qstar).card = 1 := by
      change (irredSupp (∏ P ∈ ({P₀} : Finset _), P)).card = 1
      rw [Finset.prod_singleton]
      have hPr0 := prime_of_mem_irredSupp hP0_ir
      have hir : irredSupp P₀ = {P₀} := by
        ext Q; simp only [Finset.mem_singleton]; constructor
        · intro hQ; exact prime_dvd_prime_eq (prime_of_mem_irredSupp hQ) hPr0 ((dvd_iff_mult_pos (prime_of_mem_irredSupp hQ) hPr0.ne_zero).mpr (mult_pos_of_mem_irredSupp hQ))
        · rintro rfl; exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr0 hPr0.ne_zero).mp dvd_rfl))
      rw [hir, Finset.card_singleton]
    have hQd : Sp.Qstar.natDegree = P₀.natDegree := by change (∏ P ∈ ({P₀} : Finset _), P).natDegree = _; rw [Finset.prod_singleton]
    have hv := (hvdc G Sp).trans (apSplitVdCRhs_le_of_params hL (by omega) Sp hpack.1 hpack.2 (by omega)
      (by change mAP / 14 ≤ mAP - 2 * (apSmallBadMod h S (a₁ + S * G.1) j₀).natDegree; dsimp only [mAP]; omega) h2j0 h2m14)
    rw [hQ1, pow_one, hQd] at hv
    set r := mAP - P₀.natDegree
    have hterm1 := Finset.single_le_sum (s := Finset.Icc 1 (mAP / 2)) (a := r) (f := fun r' =>
        if ∃ P ∈ irredSupp (a₁ + v₀ + S * G.1), P.natDegree = mAP - r'
        then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_left ⟨P₀, by rwa [show a₁ + S * G.1 + v₀ = a₁ + v₀ + S * G.1 by ring] at hP0_ir, by omega⟩] at hterm1
    have hterm2 := hterm1.trans (Finset.single_le_sum (f := fun v => ∑ r' ∈ Finset.Icc 1 (mAP / 2),
        if ∃ P ∈ irredSupp (a₁ + v + S * G.1), P.natDegree = mAP - r'
        then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) hv₀)
    linarith only [hv, hterm2]
  calc (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R3, avg G
      ≤ (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R3, (Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (mAP / 2),
          if ∃ P ∈ irredSupp (a₁ + v + S * G.1), P.natDegree = mAP - r
          then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ ≤ Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (mAP / 2),
          ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (a₁ + v + S * G.1), P.natDegree = mAP - r)).card : ℝ) / (2 : ℝ) ^ dG) *
          (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hcard_R3 : R3.card ≤ 2 ^ dG := (Finset.card_le_univ R3).trans_eq (card_monic_deg_zmod2 dG)
          have hle1 : (1 / (2 : ℝ) ^ dG) * (R3.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact_mod_cast hcard_R3
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R3, _ ≤ (1 / (2 : ℝ) ^ dG) * ∑ G : MonicDeg dG, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R3)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
                congr 2; exact congrArg (fun s : Finset (MonicDeg dG) => (s.card : ℝ)) (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    _ ≤ Ctail / (m : ℝ) + 4 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        have hden : ∀ v ∈ V, ∀ r ∈ Finset.Icc 1 (mAP / 2),
            ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (a₁ + v + S * G.1), P.natDegree = mAP - r)).card : ℝ) / (2 : ℝ) ^ dG) ≤
            4 / (m : ℝ) := fun v hv r hr => by
          have hrm := Finset.mem_Icc.mp hr
          obtain ⟨hS'm, hcop, _, hc'lt, hqeq⟩ := ap_quot_shift_props hSm (by omega : 1 ≤ dG) (hlt v hv)
          have h1 : ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (a₁ + v + S * G.1), P.natDegree = mAP - r)).card : ℝ) / (2 : ℝ) ^ dG) ≤
              1 / ((mAP - r : ℕ) : ℝ) := by
            refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
              (ap_prime_deg_density_le hS'm hcop hc'lt (by dsimp only [mAP] at *; omega) (by dsimp only [mAP] at *; omega))
            refine Nat.cast_le.mpr (Finset.card_le_card (fun G hG => ?_))
            obtain ⟨P, hP, hPd⟩ : ∃ P ∈ irredSupp (a₁ + v + S * G.1), P.natDegree = mAP - r := by
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
            have hPq : P ∈ irredSupp ((a₁ + v) /ₘ EuclideanDomain.gcd (a₁ + v) S + (S /ₘ EuclideanDomain.gcd (a₁ + v) S) * G.1) := by
              rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S hSm (ap_monic_deg_of_lt hSm (hlt v hv) G).1.ne_zero hP (by dsimp only [mAP] at *; omega)
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P, hPq, hPd⟩
          refine h1.trans ?_
          rw [div_le_div_iff₀ (by exact_mod_cast (by dsimp only [mAP] at *; omega : 0 < mAP - r)) hm_pos]
          have : (m : ℝ) ≤ 4 * ((mAP - r : ℕ) : ℝ) := by exact_mod_cast (by dsimp only [mAP] at *; omega : m ≤ 4 * (mAP - r))
          linarith only [this]
        calc _ ≤ ∑ _v ∈ V, ∑ r ∈ Finset.Icc 1 (mAP / 2), (4 / (m : ℝ)) * (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ))) :=
              Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hden v hv r hr) (by positivity)))
          _ = (V.card : ℝ) * ((4 / (m : ℝ)) * C3fac * ∑ r ∈ Finset.Icc 1 (mAP / 2), (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ))) := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (L : ℝ) * ((4 / (m : ℝ)) * C3fac * Ggeom) :=
              mul_le_mul (by exact_mod_cast fibreShifts_card_le h)
                (mul_le_mul_of_nonneg_left (geom_sum_rpow_half_le (6 * L + 5) (mAP / 2)) (by positivity))
                (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
          _ = _ := by ring

theorem ap_regime4_case4a_pt {L m dG m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn a₁ v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hSm : S.Monic) (hQfn : Qfn.Monic) (hS_le_Q : S.natDegree ≤ Qfn.natDegree) (hv₀ : v₀ ∈ fibreShifts h)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (hm100 : 100 * L + 100 ≤ m) (hQfn_le : 100 * L * Qfn.natDegree ≤ m)
    (hd_le : S.natDegree + dG ≤ m) (hmb : 8 * m / 10 ≤ m_box) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (G : MonicDeg dG)
    (hn0 : ∀ v ∈ fibreShifts h, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
      (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀)
    (hall_lt : ∀ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, P.natDegree < (m_box - Qfn.natDegree + 1) / 2)
    (hS1_sum : (m_box - Qfn.natDegree + 1) / 2 ≤ ∑ P ∈ ((irredSupp (sqfreePart (a₁ + S * G.1 + v₀))).filter
        (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h ∧ ¬ P ∣ Qfn ∧ ¬ P ∣ apSmallBadMod h S (a₁ + S * G.1) j₀)), P.natDegree)
    (h4a : (((irredSupp (sqfreePart (a₁ + S * G.1 + v₀))).filter
        (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h ∧ ¬ P ∣ Qfn ∧ ¬ P ∣ apSmallBadMod h S (a₁ + S * G.1) j₀)).filter
        (fun P => (m_box - Qfn.natDegree) / 3 < P.natDegree)).card ≤ 1)
    (avg : MonicDeg dG → ℝ)
    (hvdc : ∀ Sp : APAdmissibleSplit h Qfn (a₁ + S * G.1) m_box j₀, avg G ≤ apSplitVdCRhs Sp) :
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    avg G ≤ (Ctail + 4) / (m : ℝ) := by
  intro Ctail
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have hLS : 100 * (L * S.natDegree) ≤ m := by
    have : L * S.natDegree ≤ L * Qfn.natDegree := Nat.mul_le_mul_left L hS_le_Q; nlinarith only [this, hQfn_le]
  set mAP := m_box - Qfn.natDegree
  set S1 := (irredSupp (sqfreePart (a₁ + S * G.1 + v₀))).filter
    (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h ∧ ¬ P ∣ Qfn ∧ ¬ P ∣ apSmallBadMod h S (a₁ + S * G.1) j₀)
  have hS1_sub : S1 ⊆ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀ := fun P hP => by
    have hm := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v₀, hv₀, Finset.mem_filter.mpr ⟨hm.1, hm.2.1, hm.2.2.1⟩⟩, hm.2.2.2.1, hm.2.2.2.2⟩
  obtain ⟨T, hTS1, hTge, hTle⟩ := ap_greedy_4a_target hS1_sum (fun P hP => hall_lt P (hS1_sub hP)) h4a
  have hTsub : T ⊆ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀ := hTS1.trans hS1_sub
  have hM_mon : ∀ v ∈ fibreShifts h, (a₁ + S * G.1 + v).Monic ∧ (a₁ + S * G.1 + v).natDegree = S.natDegree + dG := fun v hv => by
    rw [show a₁ + S * G.1 + v = a₁ + v + S * G.1 by ring]; exact ap_monic_deg_of_lt hSm (hlt v hv) G
  have hRcap : 2 * ((badShiftPoly h).natDegree + 2 * S.natDegree + L * hstar + L * (D₀ + S.natDegree)) + Qfn.natDegree + 2 ≤ m_box := by
    rw [mul_add L D₀ S.natDegree]; omega
  let Sp := ap_buildSplitOfTarget h hSm hQfn (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
    hRcap (by omega) hTsub hTge (by dsimp only [mAP] at *; omega) (by dsimp only [mAP] at *; omega)
    (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; dsimp only [mAP] at *; omega)
  have hpack := ap_greedyBinPack_bounds (S := S) (d := S.natDegree + dG) hL hm100 hQfn_le hd_le hmb_gap hj0_cap hM_mon T
  have hRp := (apSmallBadMod_props h hSm (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2
  rw [mul_add L D₀ S.natDegree] at hRp
  have hQir : irredSupp Sp.Qstar = T := by
    change irredSupp (∏ P ∈ T, P) = T
    have hTpr : ∀ P ∈ T, Prime P := fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1
    ext P; constructor
    · intro hP; have hPr := prime_of_mem_irredSupp hP
      have hTm : (∏ Q ∈ T, Q).Monic := Polynomial.monic_prod_of_monic T _ (fun Q hQ => monic_of_ne_zero (hTpr Q hQ).ne_zero)
      obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hTm.ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
      rwa [prime_dvd_prime_eq hPr (hTpr Q hQT) hPQ]
    · intro hPT; have hTm : (∏ Q ∈ T, Q).Monic := Polynomial.monic_prod_of_monic T _ (fun Q hQ => monic_of_ne_zero (hTpr Q hQ).ne_zero)
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos (hTpr P hPT) hTm.ne_zero).mp (Finset.dvd_prod_of_mem _ hPT)))
  have hQdeg : Sp.Qstar.natDegree = ∑ P ∈ T, P.natDegree := by
    change (∏ P ∈ T, P).natDegree = _
    exact Polynomial.natDegree_prod_of_monic T _ (fun P hP => monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1).ne_zero)
  have hTj0 : T.card * j₀ ≤ mAP := by
    calc T.card * j₀ = ∑ _P ∈ T, j₀ := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => le_of_lt (Finset.mem_filter.mp (hTS1 hP)).2.1)
      _ ≤ mAP := by dsimp only [mAP] at *; omega
  have h2m14 : (2 : ℝ) ^ (-((mAP / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)) :=
    (zpow_le_zpow_right₀ (by norm_num) (by dsimp only [mAP]; omega)).trans h2gap
  have hTcard_le_m : T.card ≤ m := by
    have hTpr : ∀ P ∈ T, Prime P := fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1
    have hTdvd : (∏ P ∈ T, P) ∣ a₁ + S * G.1 + v₀ := (prod_primes_dvd_iff T hTpr _).mpr (fun P hP =>
      (dvd_iff_mult_pos (hTpr P hP) (hM_mon v₀ hv₀).1.ne_zero).mpr
        (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hTS1 hP)).1).1))
    have hdeg := Polynomial.natDegree_le_of_dvd hTdvd (hM_mon v₀ hv₀).1.ne_zero
    rw [Polynomial.natDegree_prod_of_monic T _ (fun P hP => monic_of_ne_zero (hTpr P hP).ne_zero), (hM_mon v₀ hv₀).2] at hdeg
    have h1 : T.card ≤ ∑ P ∈ T, P.natDegree := by
      calc T.card = ∑ _P ∈ T, 1 := by simp
        _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Nat.one_le_of_lt (Finset.mem_filter.mp (hTS1 hP)).2.1)
    omega
  have hv := (hvdc Sp).trans (apSplitVdCRhs_le_of_params_raw hL (by omega) Sp hpack.1 hpack.2
    (by rw [hQir]; exact hTcard_le_m)
    (by change mAP / 14 ≤ mAP - 2 * (apSmallBadMod h S (a₁ + S * G.1) j₀).natDegree; dsimp only [mAP]; omega) h2j0 h2m14)
  rw [hQir, hQdeg] at hv
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hgap_card : (7 * L + 5) * T.card + m / 20 ≤ mAP - ∑ P ∈ T, P.natDegree := by
    have h1 : 32 * ((7 * L + 5) * T.card) ≤ mAP := by
      have := Nat.mul_le_mul_right T.card hj0_ge; linarith
    have h2 : (7 * L + 5) * T.card ≤ mAP / 32 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith)
    dsimp only [mAP] at *; omega
  set k := 3 * (Sp.Bs.length + 1) + 1
  have hk_le : k ≤ 6 * L + 4 := by dsimp only [k]; have hBs_le : Sp.Bs.length + 1 ≤ 2 * L + 1 := hpack.1; omega
  have hmain : (Real.sqrt ((1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ T.card) *
      (2 : ℝ) ^ (-(((mAP - ∑ P ∈ T, P.natDegree : ℕ) : ℤ))))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ 4 / (m : ℝ) := by
    have h2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have hbase : ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ T.card ≤ (2 : ℝ) ^ ((7 * L + 5) * T.card) :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2L (by positivity)) _).trans_eq
        (by rw [← pow_add, ← pow_mul, show 6 * L + 5 + L = 7 * L + 5 by omega])
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((7 * L + 5) * T.card) := by exact_mod_cast Nat.one_le_two_pow
    have hprod : (1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ T.card) *
        (2 : ℝ) ^ (-(((mAP - ∑ P ∈ T, P.natDegree : ℕ) : ℤ))) ≤ 2 * (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) := by
      have hsubI : (((7 * L + 5) * T.card : ℕ) : ℤ) - ((mAP - ∑ P ∈ T, P.natDegree : ℕ) : ℤ) ≤ -((m / 20 : ℕ) : ℤ) := by omega
      calc _ ≤ (2 * (2 : ℝ) ^ ((7 * L + 5) * T.card)) * (2 : ℝ) ^ (-(((mAP - ∑ P ∈ T, P.natDegree : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (2 : ℝ) ^ ((((7 * L + 5) * T.card : ℕ) : ℤ) - ((mAP - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) := by
            rw [mul_assoc, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
        _ ≤ 2 * (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hsubI) (by norm_num)
    have h2m : 2 * (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)) ≤ 2 * (m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      have h2k : 2 * 2 ^ k ≤ 2 ^ (6 * L + 6) + 8 := by
        have h1 : 2 ^ k ≤ 2 ^ (6 * L + 4) := Nat.pow_le_pow_right (by decide) hk_le
        have h2 : 4 * 2 ^ (6 * L + 4) = 2 ^ (6 * L + 6) := by
          calc 4 * 2 ^ (6 * L + 4) = 2 ^ 2 * 2 ^ (6 * L + 4) := by norm_num
            _ = 2 ^ (6 * L + 6) := by rw [← pow_add]; congr 1; omega
        omega
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m))
        (by have hR : ((2 * 2 ^ k : ℕ) : ℝ) ≤ ((2 ^ (6 * L + 6) + 8 : ℕ) : ℝ) := by exact_mod_cast h2k
            push_cast at hR ⊢; linarith)
    have hsq_le : Real.sqrt (2 * (m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ))) ≤ 2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsm : Real.sqrt ((m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ))) = (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_intCast]; congr 1; push_cast; ring
      rw [hsm]; exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    calc _ ≤ (Real.sqrt (2 * (m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ)))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hprod.trans ((mul_le_mul_of_nonneg_left h2gap (by norm_num)).trans h2m))) (by positivity)
      _ ≤ (2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq_le (by positivity)
      _ = (2 : ℝ) ^ (1 / ((2 ^ k : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
          congr 1; rw [Int.cast_neg, Int.cast_natCast, show -((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) = -1 by field_simp, Real.rpow_neg_one, one_div]
      _ ≤ 4 / (m : ℝ) := by
          have h21 : (2 : ℝ) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow (n := k)) (by positivity))).trans_eq (Real.rpow_one _)
          rw [show (4 : ℝ) / (m : ℝ) = 4 * (1 / (m : ℝ)) by ring]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [add_div]; linarith

end Char2Chowla.Part25c2E
