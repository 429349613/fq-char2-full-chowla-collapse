/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2FAPSliceAndBijections

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2: Pointwise-in-`Q` Arithmetic-Progression Char-2 Chowla (`Crown Jewel C2`)

Proves the complete unconditional pointwise-in-`Q` AP Char-2 Chowla theorem:
1. `shared_prime_free_annihilation`: every prime `P ∣ Q_fn` divides `frobNormMap δ_i` for any
   `δ₁, δ₂, δ₃ ∈ Y_FN(Q_fn)` at 0 bin cost.
2. `prop_ap_multifibre_vdc`: AP Multi-Fibre VdC inside `U_AP = Y_FN(Q_fn)`.
3. `apFibreL1` & `apFibreL1_le_one`: AP fibre `L¹` average over `F ≡ a (mod Q)`.
4. `thm_ap_char2_chowla_pointwise`: for ALL `L ≥ 1`, injective `h : Fin L → (ZMod 2)[X]`,
   ALL `n ≥ 1`, ALL monic `Q` with `3 * deg Q_fn ≤ n / 2` and `3 * deg S ≤ n / 2`, and ALL `a`:
   `apFibreL1 h n Q a ≤ C * ((deg Q_fn + 1) / n)`.
-/

namespace Char2Chowla.Part25c2

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25a2
open Char2Chowla.Part25c1
open Char2Chowla.Part25c2ASub
open Char2Chowla.Part25c2A
open Char2Chowla.Part25c2B
open Char2Chowla.Part25c2C
open Char2Chowla.Part25c2D1
open Char2Chowla.Part25c2D2
open Char2Chowla.Part25c2E
open Char2Chowla.Part25c2F
open scoped Classical

/-! ## §1. Blueprint Primitives: Free Shared-Prime Annihilation, AP VdC, and `apFibreL1` -/

/-- Shared primes `P ∣ gcd(Q_fn, Q_large)` are annihilated by ANY 3 shifts in `Y_FN(Q_fn)` at 0 bin cost. -/
theorem shared_prime_free_annihilation {α β : ℕ} {Qfn P : (ZMod 2)[X]}
    (hP : P ∣ Qfn) {δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]}
    (h1 : δ₁ ∈ frobNormSubspace α β Qfn) (h2 : δ₂ ∈ frobNormSubspace α β Qfn)
    (h3 : δ₃ ∈ frobNormSubspace α β Qfn) :
    P ∣ frobNormMap δ₁ ∧ P ∣ frobNormMap δ₂ ∧ P ∣ frobNormMap δ₃ := by
  have aux : ∀ δ ∈ frobNormSubspace α β Qfn, P ∣ frobNormMap δ := fun δ hδ => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hδ
    rw [frobNormMap_splitPair]; exact dvd_trans hP (dvd_mul_right Qfn w.1)
  exact ⟨aux δ₁ h1, aux δ₂ h2, aux δ₃ h3⟩

/-- AP Multi-Fibre VdC inside `U_AP = Y_FN(Q_fn)` (`m_AP = m_box - d_fn(Q)`). -/
theorem prop_ap_multifibre_vdc (data : APFibreSplitData) :
    (|apSubBoxSum data| / (2 : ℝ) ^ data.mAP) ^ (2 ^ (3 * data.t + 1)) ≤ data.apVdCRHS :=
  prop_ap_multifibre_vdc_core data

/-- AP fibre `L¹` average over `{F ∈ MonicDeg n : Q ∣ F - a}` sliced by `F₁ = split1 F`. -/
noncomputable def apFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) (Q a : (ZMod 2)[X]) : ℝ :=
  (1 / (2 : ℝ) ^ (n - Q.natDegree)) *
    ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))|

theorem apFibreL1_nonneg {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) (Q a : (ZMod 2)[X]) :
    0 ≤ apFibreL1 h n Q a :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private theorem abs_prod_mu_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F : (ZMod 2)[X]) :
    |((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F + h i) : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]; exact_mod_cast (by
    have aux : ∀ s : Finset (Fin L), |∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F + h i)| ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, abs_mul]
        have h1 : |Char2Chowla.Part5.muZMod2 (F + h x)| ≤ 1 := by
          unfold Char2Chowla.Part5.muZMod2; simp only [UniqueFactorizationMonoid.moebius]; split_ifs <;> simp
        nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 (F + h x)), abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F + h i))]
    exact aux Finset.univ : |∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F + h i)| ≤ 1)

theorem apFibreL1_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) {n : ℕ} {Q a : (ZMod 2)[X]}
    (hQ : Q.Monic) (hQn : Q.natDegree ≤ n) : apFibreL1 h n Q a ≤ 1 := by
  unfold apFibreL1
  have hterm : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| ≤
      (((Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card : ℝ) := fun F₁ =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun F _ => abs_prod_mu_le_one h F.1)).trans_eq (by simp))
  have hpart : (∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
      ((Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card) =
      ((Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a))).card := by
    rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr (fun F h1 h2 =>
      hxy (Subtype.ext ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))))]
    refine congrArg Finset.card (by
      ext F; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]; constructor
      · rintro ⟨_, hQ1, _⟩; exact hQ1
      · intro hQ1
        have hlt : (Char2Chowla.Part5.split1 F.1).degree < ((n / 2 + 1 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split1_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        exact ⟨⟨Char2Chowla.Part5.split1 F.1, Polynomial.mem_degreeLT.mpr hlt⟩, hQ1, rfl⟩)
  have hcard_ap : ((Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a))).card = 2 ^ (n - Q.natDegree) := by
    have hrew : ((Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a))) =
        (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (a + 1 * F.1)) := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul]
      rw [Char2Chowla.Part17c.char2_sub_eq_add, add_comm]
    rw [hrew]; exact card_monicDeg_ap_dvd (dG := n) (c := a) (S' := 1) hQ isCoprime_one_right hQn
  calc apFibreL1 h n Q a
      ≤ (1 / (2 : ℝ) ^ (n - Q.natDegree)) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
          (((Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hterm F₁)) (by positivity)
    _ = (1 / (2 : ℝ) ^ (n - Q.natDegree)) * ((2 ^ (n - Q.natDegree) : ℕ) : ℝ) := by rw [← Nat.cast_sum, hpart, hcard_ap]
    _ = 1 := by push_cast; field_simp

/-! ## §2. Odd & Even AP Fibre Slice Reductions -/

private theorem ap_dvd_mod_add_iff {S a x : (ZMod 2)[X]} (_hSm : S.Monic) :
    S ∣ (x - a) ↔ S ∣ (x + a %ₘ S) := by
  have hdiv := Polynomial.modByMonic_add_div a S
  have hmod : a + a %ₘ S = S * (a /ₘ S) := by
    have h1 : a + a %ₘ S = (a %ₘ S + a %ₘ S) + S * (a /ₘ S) := by linear_combination -hdiv
    rwa [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add] at h1
  rw [Char2Chowla.Part17c.char2_sub_eq_add]
  constructor
  · intro ⟨q, hq⟩; refine ⟨q + a /ₘ S, ?_⟩
    have h1 : x + a %ₘ S = (x + a) + (a + a %ₘ S) := by
      calc _ = (x + a %ₘ S) + (a + a) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [h1, hq, hmod]; ring
  · intro ⟨q, hq⟩; refine ⟨q + a /ₘ S, ?_⟩
    have h1 : x + a = (x + a %ₘ S) + (a + a %ₘ S) := by
      calc _ = (x + a) + (a %ₘ S + a %ₘ S) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [h1, hq, hmod]; ring

private theorem card_degreeLT_ap_le {M : ℕ} {Qfn c : (ZMod 2)[X]} (hQfnm : Qfn.Monic) (hQM : Qfn.natDegree ≤ M) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M)).filter (fun F₀ => Qfn ∣ (F₀.1 - c))).card ≤ 2 ^ (M - Qfn.natDegree) := by
  set a0 := c %ₘ Qfn
  have ha0_lt : a0.degree < (M : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hQfnm) (by rw [Polynomial.degree_eq_natDegree hQfnm.ne_zero]; exact_mod_cast hQM)
  have hinj : Set.InjOn (fun F₀ : Polynomial.degreeLT (ZMod 2) M => (F₀.1 + a0) /ₘ Qfn)
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M)).filter (fun F₀ => Qfn ∣ (F₀.1 - c))) := fun x hx y hy heq => by
    have hxQ := (ap_dvd_mod_add_iff hQfnm).mp (Finset.mem_filter.mp hx).2
    have hyQ := (ap_dvd_mod_add_iff hQfnm).mp (Finset.mem_filter.mp hy).2
    have hdx := Polynomial.modByMonic_add_div (x.1 + a0) Qfn; rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQfnm).mpr hxQ, zero_add] at hdx
    have hdy := Polynomial.modByMonic_add_div (y.1 + a0) Qfn; rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQfnm).mpr hyQ, zero_add] at hdy
    dsimp only at heq; exact Subtype.ext (add_right_cancel (by rw [← hdx, ← hdy, heq]))
  have hmaps : Set.MapsTo (fun F₀ : Polynomial.degreeLT (ZMod 2) M => (F₀.1 + a0) /ₘ Qfn)
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M)).filter (fun F₀ => Qfn ∣ (F₀.1 - c)))
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (M - Qfn.natDegree))).image Subtype.val) := fun x hx => by
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨(x.1 + a0) /ₘ Qfn, ?_⟩, Finset.mem_univ _, rfl⟩)
    rw [Polynomial.mem_degreeLT]; by_cases h0 : (x.1 + a0) /ₘ Qfn = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hxQ := (ap_dvd_mod_add_iff hQfnm).mp (Finset.mem_filter.mp hx).2
      have hdx := Polynomial.modByMonic_add_div (x.1 + a0) Qfn; rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQfnm).mpr hxQ, zero_add] at hdx
      have hlt : (x.1 + a0).degree < (M : WithBot ℕ) := lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (Polynomial.mem_degreeLT.mp x.2) ha0_lt)
      rw [← hdx, Polynomial.degree_eq_natDegree (mul_ne_zero hQfnm.ne_zero h0), Polynomial.natDegree_mul hQfnm.ne_zero h0] at hlt
      have h1 : Qfn.natDegree + ((x.1 + a0) /ₘ Qfn).natDegree < M := WithBot.coe_lt_coe.mp hlt
      rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast (by omega : ((x.1 + a0) /ₘ Qfn).natDegree < M - Qfn.natDegree)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_degreeLT_zmod2]))

private theorem ap_odd_rew_L1 {L m : ℕ} (h : Fin L → (ZMod 2)[X]) {Q a : (ZMod 2)[X]} (hQ : Q.Monic)
    (hS_le : (sqPart Q hQ).natDegree < m) (hQfn_le : (frobNormConductor Q hQ).natDegree ≤ m + 1) :
    let S := sqPart Q hQ; let Qfn := frobNormConductor Q hQ; let dG := m - S.natDegree
    let a₁ := Char2Chowla.Part5.split1 a %ₘ S
    apFibreL1 h (2 * m + 1) Q a = (1 / (2 : ℝ) ^ dG) * ∑ G : MonicDeg dG,
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m + 1 - Qfn.natDegree) := by
  intro S Qfn dG a₁
  have hSm := (sqPart_props Q hQ).1
  have hQdeg : Q.natDegree = S.natDegree + Qfn.natDegree := by
    obtain ⟨_, hQsfm, _, hQeq⟩ := sqPart_props Q hQ
    conv_lhs => rw [hQeq, Polynomial.natDegree_mul (pow_ne_zero 2 hSm.ne_zero) hQsfm.ne_zero, Polynomial.natDegree_pow]
    dsimp only [S, Qfn]; rw [frobNormConductor_natDegree]; omega
  have ha1_lt : a₁.natDegree < S.natDegree + dG := by
    by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; dsimp only [S, dG]; omega
    · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 a) hSm
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hSm.ne_zero] at hlt
      have : a₁.natDegree < S.natDegree := WithBot.coe_lt_coe.mp hlt; dsimp only [S, dG] at *; omega
  unfold apFibreL1
  have hpow : (2 : ℝ) ^ (2 * m + 1 - Q.natDegree) = (2 : ℝ) ^ dG * (2 : ℝ) ^ (m + 1 - Qfn.natDegree) := by
    rw [← pow_add]; congr 1; dsimp only [S, Qfn, dG] at *; omega
  rw [hpow, show (1 : ℝ) / ((2 : ℝ) ^ dG * (2 : ℝ) ^ (m + 1 - Qfn.natDegree)) = (1 / (2 : ℝ) ^ dG) * (1 / (2 : ℝ) ^ (m + 1 - Qfn.natDegree)) by ring,
    mul_assoc, Finset.mul_sum]; congr 1
  have hsupp : ∀ F₁ : Polynomial.degreeLT (ZMod 2) ((2 * m + 1) / 2 + 1),
      (¬ (F₁.1.Monic ∧ F₁.1.natDegree = m ∧ S ∣ (F₁.1 - Char2Chowla.Part5.split1 a))) →
      (1 / (2 : ℝ) ^ (m + 1 - Qfn.natDegree)) *
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| = 0 := fun F₁ hbad => by
    have hemp : (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
      have ⟨hQa, hF1eq⟩ := (Finset.mem_filter.mp hF).2
      have hS1 := ((ap_frob_coset_equiv hQ).mp hQa).1; rw [hF1eq] at hS1
      have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
      have h1 : F₁.1 ≠ 0 := fun h0 => by
        rw [hF1eq, h0, zero_pow (by decide), mul_zero, add_zero] at hsp
        have hz : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h' => F.2.1.ne_zero (by rw [hsp, h', zero_pow (by decide)])
        have hd := F.2.2; rw [hsp, Polynomial.natDegree_pow] at hd; omega
      have hd : F₁.1.natDegree = m := by
        have hne : ((Char2Chowla.Part5.split0 F.1) ^ 2).degree ≠ (Polynomial.X * F₁.1 ^ 2).degree := by
          by_cases hz : Char2Chowla.Part5.split0 F.1 = 0
          · rw [hz, zero_pow (by decide), Polynomial.degree_zero, Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1))]; exact WithBot.bot_ne_coe
          · rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hz), Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow]
            intro heq
            have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 1 + 2 * F₁.1.natDegree := by exact_mod_cast heq
            omega
        have hFd : F.1.degree = ((2 * m + 1 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        rw [hsp, hF1eq] at hFd
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · rw [Polynomial.degree_add_eq_right_of_degree_lt hlt', Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
            Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hFd
          have h2 : 1 + 2 * F₁.1.natDegree = 2 * m + 1 := by exact_mod_cast hFd
          omega
        · rw [Polynomial.degree_add_eq_left_of_degree_lt hgt'] at hFd
          have hz : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h0 => by
            rw [h0, zero_pow (by decide), Polynomial.degree_zero] at hFd; exact WithBot.bot_ne_coe hFd
          rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hz), Polynomial.natDegree_pow] at hFd
          have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 2 * m + 1 := by exact_mod_cast hFd
          omega
      exact hbad ⟨monic_of_ne_zero h1, hd, hS1⟩
    rw [hemp, Finset.sum_empty, abs_zero, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun F₁ => F₁.1.Monic ∧ F₁.1.natDegree = m ∧ S ∣ (F₁.1 - Char2Chowla.Part5.split1 a))
    (fun F₁ _ hne => by by_contra hbad; exact hne (hsupp F₁ hbad))]
  symm; refine Finset.sum_bij (fun G _ => ⟨a₁ + S * G.1, by
    have hMd := ap_monic_deg_of_lt hSm ha1_lt G
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]
    exact_mod_cast (by dsimp only [S, dG]; omega : S.natDegree + dG < (2 * m + 1) / 2 + 1)⟩) ?_ ?_ ?_ ?_
  · intro G _; have hMd := ap_monic_deg_of_lt hSm ha1_lt G
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMd.1, by dsimp only [S, dG] at *; omega, (ap_dvd_mod_add_iff hSm).mpr ?_⟩
    rw [show a₁ + S * G.1 + a₁ = (a₁ + a₁) + S * G.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right S G.1
  · intro G₁ _ G₂ _ heq; exact Subtype.ext (mul_left_cancel₀ hSm.ne_zero (add_left_cancel (congrArg Subtype.val heq)))
  · intro F₁ hF₁; obtain ⟨_, hF1d, hSF1⟩ := (Finset.mem_filter.mp hF₁).2
    obtain ⟨G, hG⟩ := (ap_dvd_mod_add_iff hSm).mp hSF1
    have hG0 : G ≠ 0 := fun h0 => by rw [h0, mul_zero] at hG; rw [Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hG] at hF1d; dsimp only [S, dG, a₁] at *; omega
    have hGd : G.natDegree = dG := by
      have hd : (F₁.1 + a₁).natDegree = m := by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF1d]; dsimp only [S, dG] at *; omega), hF1d]
      rw [hG, Polynomial.natDegree_mul hSm.ne_zero hG0] at hd; dsimp only [S, dG] at *; omega
    refine ⟨⟨G, monic_of_ne_zero hG0, hGd⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only; rw [← hG, ← add_assoc, add_comm a₁, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  · intro G _; rw [one_div_mul_eq_div]

private theorem ap_odd_case_bound {L m : ℕ} (hL : 1 ≤ L) {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {Q a : (ZMod 2)[X]} (hQ : Q.Monic)
    {M₀ j₀ hstar D₀ : ℕ} (hmM : M₀ ≤ m) (hM0_ge : 400 * L + 400 + 4 * shiftMaxDeg h + 40 * (badShiftPoly h).natDegree ≤ M₀)
    (hQfn_le : 100 * L * (frobNormConductor Q hQ).natDegree ≤ m)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hjh_D0 : j₀ + hstar ≤ D₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2hs : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk : (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hlog20 : ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ)) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
    apFibreL1 h (2 * m + 1) Q a ≤
      ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
        2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom) *
      (((frobNormConductor Q hQ).natDegree + 1 : ℕ) : ℝ) / (m : ℝ) := by
  intro V Csqf Creg2 Ctail C3fac C4bfac Ggeom
  set S := sqPart Q hQ; set Qfn := frobNormConductor Q hQ
  have hSm := (sqPart_props Q hQ).1; have hQfnm := frobNormConductor_monic Q hQ
  have hS_le_Q : S.natDegree ≤ Qfn.natDegree := by dsimp only [S, Qfn]; rw [frobNormConductor_natDegree]; omega
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  set dG := m - S.natDegree; set a₁ := Char2Chowla.Part5.split1 a %ₘ S
  have ha1_lt : a₁.natDegree < S.natDegree + dG := by
    by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; omega
    · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 a) hSm
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hSm.ne_zero] at hlt
      have : a₁.natDegree < S.natDegree := WithBot.coe_lt_coe.mp hlt; omega
  have hlt_v : ∀ v ∈ V, (a₁ + v).natDegree < S.natDegree + dG := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ha1_lt (by have := (split_deg_le_shiftMaxDeg h i).2; omega))
  rw [ap_odd_rew_L1 h hQ (by dsimp only [S] at *; omega) (by dsimp only [Qfn] at *; omega)]
  have havg1 : ∀ G : MonicDeg dG,
      0 ≤ |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m + 1 - Qfn.natDegree) ∧
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m + 1 - Qfn.natDegree) ≤ 1 := fun G => by
    refine ⟨by positivity, ?_⟩; rw [div_le_one (by positivity)]
    have hcard_le : ((Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1)).card ≤ 2 ^ (m + 1 - Qfn.natDegree) := by
      let f : MonicDeg (2 * m + 1) → Polynomial.degreeLT (ZMod 2) (m + 1) := fun F =>
        ⟨Char2Chowla.Part5.split0 F.1, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split0_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)⟩
      refine (Finset.card_le_card_of_injOn f (fun F hF => by
        have hm := (Finset.mem_filter.mp hF).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have h2 := ((ap_frob_coset_equiv hQ).mp hm.1).2; rwa [hm.2] at h2)
        (fun F₁ h1 F₂ h2 heq => Subtype.ext (by
          have h0eq : Char2Chowla.Part5.split0 F₁.1 = Char2Chowla.Part5.split0 F₂.1 := congrArg Subtype.val heq
          rw [Char2Chowla.Part5.frobenius_split_exists F₁.1, Char2Chowla.Part5.frobenius_split_exists F₂.1,
            h0eq, (Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]))).trans
        (card_degreeLT_ap_le hQfnm (by omega))
    have hcardR : (((Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1)).card : ℝ) ≤
        (2 : ℝ) ^ (m + 1 - Qfn.natDegree) := by exact_mod_cast hcard_le
    exact (Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_le_sum (fun F _ => abs_prod_mu_le_one h F.1)).trans_eq (by simp)).trans hcardR)
  have hbd := ap_unified_slice_L1 (m_box := m + 1) (K := 1) hL hSm hQfnm hS_le_Q hlt_v (by omega) hQfn_le le_rfl (by omega)
    (by dsimp only [S, dG] at *; omega) (by dsimp only [S, dG] at *; omega) (by omega) (by simp)
    (by dsimp only [S, Qfn, dG] at *; omega) (by dsimp only [S, Qfn, dG] at *; omega) hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20
    _ havg1 (fun G Sp => by
      have hMd := ap_monic_deg_of_lt hSm ha1_lt G
      have hSF1 : S ∣ (a₁ + S * G.1 - Char2Chowla.Part5.split1 a) := (ap_dvd_mod_add_iff hSm).mpr (by
        rw [show a₁ + S * G.1 + a₁ = (a₁ + a₁) + S * G.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right S G.1)
      exact ap_odd_fibre_avg_le_vdc hinj hQ (by omega) (by dsimp only [Qfn] at *; omega) (F₁ := ⟨a₁ + S * G.1, hMd.1, by dsimp only [S, dG] at *; omega⟩) hSF1 Sp)
  refine hbd.trans_eq ?_; dsimp only [Csqf, Creg2, Ctail, C3fac, C4bfac, Ggeom, Qfn]; ring

private theorem geom_sum_two_pow_neg_mul_sq (N : ℕ) :
    ∑ K ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 ≤ 6 := by
  have aux : ∀ n : ℕ, ∑ K ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 =
      6 - (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 6) := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; rw [pow_succ]; ring
  rw [aux N]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N * ((N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) by positivity]

private theorem ap_even_fTerm_le_one {L m : ℕ} (h : Fin L → (ZMod 2)[X]) {Q a : (ZMod 2)[X]}
    (hQ : Q.Monic) (hQfn_le : (frobNormConductor Q hQ).natDegree ≤ m)
    (F₁ : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1)) :
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - (frobNormConductor Q hQ).natDegree) ≤ 1 := by
  set Qfn := frobNormConductor Q hQ; have hQfnm := frobNormConductor_monic Q hQ
  rw [div_le_one (by positivity)]
  have hcard : ((Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card ≤ 2 ^ (m - Qfn.natDegree) := by
    let g : MonicDeg (2 * m) → MonicDeg m := fun F => ⟨Char2Chowla.Part5.split0 F.1, by
      have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
      have h0_ne : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by decide), zero_add] at hsp
        have h1 : Char2Chowla.Part5.split1 F.1 ≠ 0 := fun hz => F.2.1.ne_zero (by rw [hsp, hz, zero_pow (by decide), mul_zero])
        have hd := F.2.2; rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd; omega
      have hd : (Char2Chowla.Part5.split0 F.1).natDegree = m := by
        have hne_deg : ((Char2Chowla.Part5.split0 F.1) ^ 2).degree ≠ (Polynomial.X * (Char2Chowla.Part5.split1 F.1) ^ 2).degree := by
          by_cases h1 : Char2Chowla.Part5.split1 F.1 = 0
          · rw [h1, zero_pow (by decide), mul_zero, Polynomial.degree_zero, Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0_ne)]; exact WithBot.coe_ne_bot
          · rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0_ne), Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow]
            intro heq
            have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 1 + 2 * (Char2Chowla.Part5.split1 F.1).natDegree := by exact_mod_cast heq
            omega
        have hFd : F.1.degree = ((2 * m : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        rw [hsp] at hFd
        rcases lt_or_gt_of_ne hne_deg with hlt' | hgt'
        · rw [Polynomial.degree_add_eq_right_of_degree_lt hlt'] at hFd
          have h1 : Char2Chowla.Part5.split1 F.1 ≠ 0 := fun hz => by
            rw [hz, zero_pow (by decide), mul_zero, Polynomial.degree_zero] at hFd
            exact WithBot.bot_ne_coe hFd
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
            Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hFd
          have h2 : 1 + 2 * (Char2Chowla.Part5.split1 F.1).natDegree = 2 * m := by exact_mod_cast hFd
          omega
        · rw [Polynomial.degree_add_eq_left_of_degree_lt hgt', Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0_ne), Polynomial.natDegree_pow] at hFd
          have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 2 * m := by exact_mod_cast hFd
          omega
      exact ⟨monic_of_ne_zero h0_ne, hd⟩⟩
    exact (Finset.card_le_card_of_injOn g (fun F hF => by
      have hm := (Finset.mem_filter.mp hF).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have h2 := ((ap_frob_coset_equiv hQ).mp hm.1).2
      rw [hm.2, Char2Chowla.Part17c.char2_sub_eq_add, add_comm] at h2; simpa using h2)
      (fun x hx y hy heq => Subtype.ext (by
        have h0eq : Char2Chowla.Part5.split0 x.1 = Char2Chowla.Part5.split0 y.1 := congrArg Subtype.val heq
        rw [Char2Chowla.Part5.frobenius_split_exists x.1, Char2Chowla.Part5.frobenius_split_exists y.1,
          h0eq, (Finset.mem_filter.mp hx).2.2, (Finset.mem_filter.mp hy).2.2]))).trans_eq
      (card_monicDeg_ap_dvd (dG := m) hQfnm isCoprime_one_right hQfn_le)
  have hcardR : (((Finset.univ : Finset (MonicDeg (2 * m))).filter
      (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card : ℝ) ≤ (2 : ℝ) ^ (m - Qfn.natDegree) := by
    exact_mod_cast hcard
  exact (Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_le_sum (fun F _ => abs_prod_mu_le_one h F.1)).trans_eq (by simp)).trans hcardR)

private theorem ap_even_rew_split {L m Kmax : ℕ} (h : Fin L → (ZMod 2)[X]) {Q a : (ZMod 2)[X]}
    (hQ : Q.Monic) (hKmax_lt : (sqPart Q hQ).natDegree + Kmax < m) (hQfn_le : (frobNormConductor Q hQ).natDegree ≤ m) :
    let S := sqPart Q hQ; let Qfn := frobNormConductor Q hQ; let a₁ := Char2Chowla.Part5.split1 a %ₘ S
    apFibreL1 h (2 * m) Q a ≤ (1 / 2 : ℝ) ^ Kmax +
      ∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K - S.natDegree)) *
        ∑ G : MonicDeg (m - K - S.natDegree),
          |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1),
              ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - Qfn.natDegree)) := by
  intro S Qfn a₁
  have hSm := (sqPart_props Q hQ).1
  have hQdeg : Q.natDegree = S.natDegree + Qfn.natDegree := by
    obtain ⟨_, hQsfm, _, hQeq⟩ := sqPart_props Q hQ
    conv_lhs => rw [hQeq, Polynomial.natDegree_mul (pow_ne_zero 2 hSm.ne_zero) hQsfm.ne_zero, Polynomial.natDegree_pow]
    dsimp only [S, Qfn]
    rw [frobNormConductor_natDegree]; omega
  let fTerm : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1) → ℝ := fun F₁ =>
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - Qfn.natDegree)
  set GoodF1 := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1))).filter
    (fun F₁ => F₁.1.degree < (m : WithBot ℕ) ∧ S ∣ (F₁.1 - Char2Chowla.Part5.split1 a))
  have hL1_eq : apFibreL1 h (2 * m) Q a = (1 / (2 : ℝ) ^ (m - S.natDegree)) * ∑ F₁ ∈ GoodF1, fTerm F₁ := by
    unfold apFibreL1
    have hpow : (2 : ℝ) ^ (2 * m - Q.natDegree) = (2 : ℝ) ^ (m - S.natDegree) * (2 : ℝ) ^ (m - Qfn.natDegree) := by
      rw [← pow_add]; congr 1; dsimp only [S, Qfn] at *; omega
    rw [hpow, show (1 : ℝ) / ((2 : ℝ) ^ (m - S.natDegree) * (2 : ℝ) ^ (m - Qfn.natDegree)) =
        (1 / (2 : ℝ) ^ (m - S.natDegree)) * (1 / (2 : ℝ) ^ (m - Qfn.natDegree)) by ring, mul_assoc, Finset.mul_sum]; congr 1
    rw [← Finset.sum_filter_of_ne (p := fun F₁ : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1) =>
      F₁.1.degree < (m : WithBot ℕ) ∧ S ∣ (F₁.1 - Char2Chowla.Part5.split1 a)) (fun F₁ _ hne => by
      by_contra hbad; apply hne
      have hemp : (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
        have ⟨hQa, hF1eq⟩ := (Finset.mem_filter.mp hF).2
        have hS1 := ((ap_frob_coset_equiv hQ).mp hQa).1; rw [hF1eq] at hS1
        have hltm : F₁.1.degree < (m : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [← hF1eq, Char2Chowla.Part17d.coeff_split1_eq]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        exact hbad ⟨hltm, hS1⟩
      rw [hemp, Finset.sum_empty, abs_zero, mul_zero])]
    exact Finset.sum_congr rfl (fun F₁ _ => by dsimp only [fTerm]; rw [one_div_mul_eq_div])
  set TailF1 := GoodF1.filter (fun F₁ => F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ))
  set MainF1 := GoodF1.filter (fun F₁ => ¬ F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ))
  have hTail_card : TailF1.card ≤ 2 ^ (m - Kmax - S.natDegree) := by
    refine (Finset.card_le_card_of_injOn
      (f := fun F₁ : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1) =>
        (⟨if h : F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ) then F₁.1 else 0, by
          split_ifs with hlt; · exact Polynomial.mem_degreeLT.mpr hlt
          · exact Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩ : Polynomial.degreeLT (ZMod 2) (m - Kmax)))
      (fun x hx => by
        have hm := Finset.mem_filter.mp hx
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        dsimp only; rw [dite_eq_left hm.2]; exact (Finset.mem_filter.mp hm.1).2.2)
      (fun x hx y hy heq => by
        have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
        have hv := congrArg Subtype.val heq; dsimp only at hv; rw [dite_eq_left h1, dite_eq_left h2] at hv; exact Subtype.ext hv)).trans
      (card_degreeLT_ap_le hSm (by dsimp only [S] at *; omega))
  have hTail_le : (1 / (2 : ℝ) ^ (m - S.natDegree)) * ∑ F₁ ∈ TailF1, fTerm F₁ ≤ (1 / 2 : ℝ) ^ Kmax := by
    calc _ ≤ (1 / (2 : ℝ) ^ (m - S.natDegree)) * (TailF1.card : ℝ) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum (fun F₁ _ => ap_even_fTerm_le_one h hQ hQfn_le F₁)).trans_eq (by simp)) (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ (m - S.natDegree)) * (2 : ℝ) ^ (m - Kmax - S.natDegree) := mul_le_mul_of_nonneg_left (by exact_mod_cast hTail_card) (by positivity)
      _ = (1 / 2 : ℝ) ^ Kmax := by
          rw [_root_.one_div_pow, one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; dsimp only [S] at *; omega
  have hMain_eq : (1 / (2 : ℝ) ^ (m - S.natDegree)) * ∑ F₁ ∈ MainF1, fTerm F₁ =
      ∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K - S.natDegree)) *
        ∑ G : MonicDeg (m - K - S.natDegree),
          |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1),
              ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - Qfn.natDegree)) := by
    have hbij : ∑ F₁ ∈ MainF1, fTerm F₁ = ∑ K ∈ Finset.Icc 1 Kmax, ∑ G : MonicDeg (m - K - S.natDegree),
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - Qfn.natDegree) := by
      have hsig := Finset.sum_sigma (Finset.Icc 1 Kmax)
        (fun K => (Finset.univ : Finset (MonicDeg (m - K - S.natDegree))))
        (fun p => |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * p.2.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - Qfn.natDegree))
      rw [← hsig]; symm
      refine Finset.sum_bij (fun p hp => ⟨a₁ + S * p.2.1, by
        have hK := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
        have ha1_lt : a₁.natDegree < S.natDegree + (m - p.1 - S.natDegree) := by
          by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; dsimp only [S] at *; omega
          · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 a) hSm
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hSm.ne_zero] at hlt
            have : a₁.natDegree < S.natDegree := WithBot.coe_lt_coe.mp hlt; dsimp only [S] at *; omega
        have hMd := ap_monic_deg_of_lt hSm ha1_lt p.2
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; exact_mod_cast (by dsimp only [S] at *; omega : S.natDegree + (m - p.1 - S.natDegree) < 2 * m / 2 + 1)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        have hK := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
        have ha1_lt : a₁.natDegree < S.natDegree + (m - p.1 - S.natDegree) := by
          by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; dsimp only [S] at *; omega
          · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 a) hSm
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hSm.ne_zero] at hlt
            have : a₁.natDegree < S.natDegree := WithBot.coe_lt_coe.mp hlt; dsimp only [S] at *; omega
        have hMd := ap_monic_deg_of_lt hSm ha1_lt p.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (ap_dvd_mod_add_iff hSm).mpr ?_⟩, ?_⟩
        · rw [Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; exact_mod_cast (by dsimp only [S] at *; omega : S.natDegree + (m - p.1 - S.natDegree) < m)
        · rw [show a₁ + S * p.2.1 + a₁ = (a₁ + a₁) + S * p.2.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right S p.2.1
        · rw [Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; push Not; exact_mod_cast (by dsimp only [S] at *; omega : m - Kmax ≤ S.natDegree + (m - p.1 - S.natDegree))
      · intro p₁ hp₁ p₂ hp₂ heq
        have hK1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1; have hK2 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
        have hGeq : p₁.2.1 = p₂.2.1 := mul_left_cancel₀ hSm.ne_zero (add_left_cancel (congrArg Subtype.val heq))
        have hKd : m - p₁.1 - S.natDegree = m - p₂.1 - S.natDegree := by rw [← p₁.2.2.2, ← p₂.2.2.2, hGeq]
        have hKeq : p₁.1 = p₂.1 := by dsimp only [S] at *; omega
        cases p₁; cases p₂; dsimp only at hKeq hGeq; subst hKeq; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hGeq))
      · intro F₁ hF₁
        have hm := Finset.mem_filter.mp hF₁; have hg := Finset.mem_filter.mp hm.1
        have hF1_0 : F₁.1 ≠ 0 := fun h0 => hm.2 (by rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)
        have hge : m - Kmax ≤ F₁.1.natDegree := by
          have hnot := hm.2; rw [Polynomial.degree_eq_natDegree hF1_0] at hnot; push Not at hnot; exact WithBot.coe_le_coe.mp hnot
        have hlt : F₁.1.natDegree < m := by have h := hg.2.1; rw [Polynomial.degree_eq_natDegree hF1_0] at h; exact WithBot.coe_lt_coe.mp h
        set K := m - F₁.1.natDegree
        obtain ⟨G, hG⟩ := (ap_dvd_mod_add_iff hSm).mp hg.2.2
        have ha1_lt' : a₁.natDegree < F₁.1.natDegree := by
          by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; dsimp only [S] at *; omega
          · have hlt' := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 a) hSm
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hSm.ne_zero] at hlt'
            have : a₁.natDegree < S.natDegree := WithBot.coe_lt_coe.mp hlt'; dsimp only [S] at *; omega
        have hG0 : G ≠ 0 := fun h0 => by rw [h0, mul_zero] at hG; rw [Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hG] at ha1_lt'; dsimp only [S, a₁] at *; omega
        have hGd : G.natDegree = m - K - S.natDegree := by
          have hd : (F₁.1 + a₁).natDegree = F₁.1.natDegree := Polynomial.natDegree_add_eq_left_of_natDegree_lt ha1_lt'
          rw [hG, Polynomial.natDegree_mul hSm.ne_zero hG0] at hd; dsimp only [K, S] at *; omega
        refine ⟨⟨K, ⟨G, monic_of_ne_zero hG0, hGd⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [K]; omega, by dsimp only [K]; omega⟩, Finset.mem_univ _⟩, Subtype.ext ?_⟩
        dsimp only; rw [← hG, ← add_assoc, add_comm a₁, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl (fun K hK => ?_)
    have hKm := Finset.mem_Icc.mp hK
    have hpow : (1 / (2 : ℝ) ^ (m - S.natDegree)) = (1 / 2 : ℝ) ^ K * (1 / (2 : ℝ) ^ (m - K - S.natDegree)) := by
      rw [_root_.one_div_pow, one_div_mul_one_div, ← pow_add]; congr 2; dsimp only [S] at *; omega
    rw [hpow, mul_assoc]
  rw [hL1_eq, ← Finset.sum_filter_add_sum_filter_not GoodF1 (fun F₁ => F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ)), mul_add, hMain_eq]
  exact add_le_add hTail_le le_rfl

private theorem ap_even_case_bound {L m : ℕ} (hL : 1 ≤ L) {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {Q a : (ZMod 2)[X]} (hQ : Q.Monic)
    {M₀ j₀ hstar D₀ : ℕ} (hmM : M₀ ≤ m) (hM0_ge : 400 * L + 400 + 4 * shiftMaxDeg h + 40 * (badShiftPoly h).natDegree ≤ M₀)
    (hQfn_le : 100 * L * (frobNormConductor Q hQ).natDegree ≤ m)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hjh_D0 : j₀ + hstar ≤ D₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2hs : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk : (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hlog20 : ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ))
    (hhstar_def : hstar = 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
    apFibreL1 h (2 * m) Q a ≤
      (6 * ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
        2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom) + 1) *
      (((frobNormConductor Q hQ).natDegree + 1 : ℕ) : ℝ) / (m : ℝ) := by
  intro V Csqf Creg2 Ctail C3fac C4bfac Ggeom
  set S := sqPart Q hQ; set Qfn := frobNormConductor Q hQ; set a₁ := Char2Chowla.Part5.split1 a %ₘ S
  have hSm := (sqPart_props Q hQ).1; have hQfnm := frobNormConductor_monic Q hQ
  have hS_le_Q : S.natDegree ≤ Qfn.natDegree := by dsimp only [S, Qfn]; rw [frobNormConductor_natDegree]; omega
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  set Kmax := Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1
  have hKmax_le : 4 * Kmax = hstar := by dsimp only [Kmax]; omega
  have hhs_L : L * hstar ≤ m / 12 := by omega
  have hhs_le : hstar ≤ m / 12 := le_trans (Nat.le_mul_of_pos_left _ hL) hhs_L
  have h2Kmax : (1 / 2 : ℝ) ^ Kmax ≤ 1 / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [_root_.one_div_pow, one_div, one_div]; refine inv_anti₀ hm_pos ?_
    rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    conv_lhs => rw [← Real.exp_log hm_pos]
    refine Real.exp_le_exp.mpr ?_
    have hKge : Real.log (m : ℝ) / Real.log 2 ≤ (Kmax : ℝ) := by dsimp only [Kmax]; push_cast; linarith [Nat.le_ceil (Real.log (m : ℝ) / Real.log 2)]
    rw [div_le_iff₀ hlog2] at hKge; linarith only [hKge]
  set Cslice : ℝ := (L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
    2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom
  have hCslice_nn : 0 ≤ Cslice := by
    have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have _ := eulerFacSq_nonneg (p.1 + p.2); positivity)
    have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
      have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) < 1 := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
      linarith only [hlt'])
    dsimp only [Cslice, Ctail, C3fac, C4bfac]
    have h1 : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := by positivity
    have h2 : 0 ≤ 4 * (L : ℝ) * (1 + 2 ^ (6 * L + 5) * (L : ℝ)) * Ggeom := mul_nonneg (by positivity) hGnn
    have h3 : 0 ≤ 25 * (1 + (2 ^ (6 * L + 5) * (L : ℝ)) ^ 2) * Ggeom := mul_nonneg (by positivity) hGnn
    linarith only [h1, h2, h3, hR2nn, show (0 : ℝ) ≤ 20004 * (L : ℝ) + 40000 + 2 * (2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4) + 4 by positivity]
  have hslice_bd : ∀ K ∈ Finset.Icc 1 Kmax,
      ((1 / (2 : ℝ) ^ (m - K - S.natDegree)) * ∑ G : MonicDeg (m - K - S.natDegree),
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + S * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - Qfn.natDegree)) ≤
      Cslice * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := fun K hK => by
    have hKm := Finset.mem_Icc.mp hK; set dG := m - K - S.natDegree
    have ha1_lt : a₁.natDegree < S.natDegree + dG := by
      by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; omega
      · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 a) hSm
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hSm.ne_zero] at hlt
        have : a₁.natDegree < S.natDegree := WithBot.coe_lt_coe.mp hlt; omega
    have hlt_v : ∀ v ∈ V, (a₁ + v).natDegree < S.natDegree + dG := fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ha1_lt (by have := (split_deg_le_shiftMaxDeg h i).2; omega))
    have hmb_gap : (2 * L + 1) * (m - (m - (2 * K - 1))) ≤ m / 10 := by
      have hhs_24 : 2 * (L * hstar) ≤ m / 12 := by
        have hLD : L * hstar ≤ L * D₀ := Nat.mul_le_mul_left L (by omega)
        omega
      have h1 : m - (m - (2 * K - 1)) ≤ 2 * K := by omega
      have h2 : (2 * L + 1) * (m - (m - (2 * K - 1))) ≤ (2 * L + 1) * (2 * K) := Nat.mul_le_mul_left _ h1
      have h3 : (2 * L + 1) * (2 * K) ≤ 6 * (L * K) := by nlinarith only [hL]
      have h4 : 4 * (L * K) ≤ L * hstar := by nlinarith only [hKm.2, hKmax_le]
      omega
    exact ap_unified_slice_L1 (m_box := m - (2 * K - 1)) (K := K) hL hSm hQfnm hS_le_Q hlt_v
      (by simp only [S, Qfn, dG] at *; omega) hQfn_le hKm.1 (by simp only [S, Qfn, dG] at *; omega)
      (by simp only [S, Qfn, dG] at *; omega) (by simp only [S, Qfn, dG] at *; omega)
      (by simp only [S, Qfn, dG] at *; omega) hmb_gap (by simp only [S, Qfn, dG] at *; omega)
      (by simp only [S, Qfn, dG] at *; omega) hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20
      _ (fun G => ⟨by positivity, ap_even_fTerm_le_one h hQ (by dsimp only [Qfn] at *; omega) ⟨a₁ + S * G.1, by
        have hMd := ap_monic_deg_of_lt hSm ha1_lt G
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; exact_mod_cast (by dsimp only [S, dG] at *; omega : S.natDegree + dG < 2 * m / 2 + 1)⟩⟩)
      (fun G Sp => by
        have hMd := ap_monic_deg_of_lt hSm ha1_lt G
        have hSF1 : S ∣ (a₁ + S * G.1 - Char2Chowla.Part5.split1 a) := (ap_dvd_mod_add_iff hSm).mpr (by
          rw [show a₁ + S * G.1 + a₁ = (a₁ + a₁) + S * G.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right S G.1)
        exact ap_even_fibre_avg_le_vdc hinj hQ hKm.1 (by dsimp only [S, Qfn, dG] at *; omega) (by dsimp only [S, Qfn, dG] at *; omega) (F₁ := ⟨a₁ + S * G.1, hMd.1, by dsimp only [S, dG] at *; omega⟩) hSF1 Sp)
  calc apFibreL1 h (2 * m) Q a
      ≤ (1 / 2 : ℝ) ^ Kmax + ∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * (Cslice * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ))) :=
        (ap_even_rew_split h hQ (by dsimp only [S, Qfn] at *; omega) (by dsimp only [Qfn] at *; omega)).trans
          (add_le_add le_rfl (Finset.sum_le_sum (fun K hK => mul_le_mul_of_nonneg_left (hslice_bd K hK) (by positivity))))
    _ ≤ (((Qfn.natDegree + 1 : ℕ) : ℝ)) / (m : ℝ) + 6 * Cslice * (((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        refine add_le_add (h2Kmax.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos _) (by positivity))) ?_
        calc _ = (∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2) * (Cslice * (((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ))) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun K _ => by ring)
          _ ≤ 6 * (Cslice * (((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ))) :=
              mul_le_mul_of_nonneg_right (geom_sum_two_pow_neg_mul_sq Kmax) (mul_nonneg hCslice_nn (by positivity))
          _ = _ := by ring
    _ = _ := by ring

/-! ## §3. Main Theorem: Pointwise-in-`Q` AP Char-2 Chowla (`Crown Jewel C2`) -/

/-- **Theorem (Pointwise-in-`Q` AP Char-2 Chowla, Crown Jewel C2)**:
for ALL `L ≥ 1`, injective `h : Fin L → (ZMod 2)[X]`, ALL `n ≥ 1`, ALL monic `Q` with
`3 * deg Q_fn ≤ n / 2` and `3 * deg S ≤ n / 2`, and ALL `a ∈ (ZMod 2)[X]`:
`apFibreL1 h n Q a ≤ C * ((deg Q_fn + 1) / n)`. -/
theorem thm_ap_char2_chowla_pointwise (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ Q : (ZMod 2)[X], (hQ : Q.Monic) →
      3 * (frobNormConductor Q hQ).natDegree ≤ n / 2 →
      3 * (sqPart Q hQ).natDegree ≤ n / 2 →
      ∀ a : (ZMod 2)[X],
        apFibreL1 h n Q a ≤ C * (((frobNormConductor Q hQ).natDegree + 1 : ℝ) / (n : ℝ)) := by
  set V := fibreShifts h; set H_max := shiftMaxDeg h; set D_bad := (badShiftPoly h).natDegree
  obtain ⟨M₀, hM0_ge, hM0_spec⟩ := ap_exists_large_m_params L D_bad H_max hL
  set Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  set Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
    64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
  set Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
  set C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
  set C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
  set Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
  set Cslice : ℝ := (L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
    2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom
  set C : ℝ := 3 * (6 * Cslice + 1) + 300 * (L : ℝ) + 3 * (M₀ : ℝ) + 10
  have hCslice_nn : 0 ≤ Cslice := by
    have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have _ := eulerFacSq_nonneg (p.1 + p.2); positivity)
    have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
      have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) < 1 := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
      linarith only [hlt'])
    dsimp only [Cslice, Ctail, C3fac, C4bfac]
    have h1 : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := by positivity
    have h2 : 0 ≤ 4 * (L : ℝ) * (1 + 2 ^ (6 * L + 5) * (L : ℝ)) * Ggeom := mul_nonneg (by positivity) hGnn
    have h3 : 0 ≤ 25 * (1 + (2 ^ (6 * L + 5) * (L : ℝ)) ^ 2) * Ggeom := mul_nonneg (by positivity) hGnn
    linarith only [h1, h2, h3, hR2nn, show (0 : ℝ) ≤ 20004 * (L : ℝ) + 40000 + 2 * (2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4) + 4 by positivity]
  have hCpos : 0 < C := by dsimp only [C]; linarith only [hCslice_nn, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
  refine ⟨C, hCpos, fun n hn Q hQ hQfn3 hS3 a => ?_⟩
  set m := n / 2; set Qfn := frobNormConductor Q hQ
  have hQdeg_le : Q.natDegree ≤ n := by
    obtain ⟨hSm, hQsfm, _, hQeq⟩ := sqPart_props Q hQ
    have h1 : Q.natDegree = (sqPart Q hQ).natDegree + Qfn.natDegree := by
      conv_lhs => rw [hQeq, Polynomial.natDegree_mul (pow_ne_zero 2 hSm.ne_zero) hQsfm.ne_zero, Polynomial.natDegree_pow]
      rw [frobNormConductor_natDegree]; omega
    omega
  by_cases htriv : m < M₀ ∨ m < 100 * L * Qfn.natDegree
  · refine (apFibreL1_le_one h hQ hQdeg_le).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [mul_div_assoc', one_le_div hn_pos]
    have hQ1 : (1 : ℝ) ≤ (Qfn.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Qfn.natDegree]
    rcases htriv with hm_sm | hm_Q
    · have hn_le : (n : ℝ) ≤ 3 * (M₀ : ℝ) + 2 := by exact_mod_cast (by omega : n ≤ 3 * M₀ + 2)
      nlinarith only [hn_le, hQ1, hCslice_nn, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
    · have hn_le : (n : ℝ) ≤ 300 * (L : ℝ) * ((Qfn.natDegree : ℝ) + 1) + 2 := by
        have h1 : n ≤ 300 * L * (Qfn.natDegree + 1) + 2 := by
          have hm1 : n ≤ 2 * m + 1 := by omega
          have hm2 : 2 * m ≤ 200 * L * Qfn.natDegree := by linarith [hm_Q]
          have hm3 : 200 * L * Qfn.natDegree ≤ 300 * L * (Qfn.natDegree + 1) := by
            have : 200 * Qfn.natDegree ≤ 300 * (Qfn.natDegree + 1) := by omega
            calc 200 * L * Qfn.natDegree = L * (200 * Qfn.natDegree) := by ring
              _ ≤ L * (300 * (Qfn.natDegree + 1)) := Nat.mul_le_mul_left L this
              _ = 300 * L * (Qfn.natDegree + 1) := by ring
          omega
        exact_mod_cast h1
      nlinarith only [hn_le, hQ1, hCslice_nn, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
  · push Not at htriv
    obtain ⟨hj0_ge, hjh_D0, hj0_cap, hR_sum, h2j0, h2hs, hrk, h2gap, hlog20⟩ := hM0_spec m htriv.1
    have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hscale : (6 * Cslice + 1) * ((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) ≤
        C * (((Qfn.natDegree : ℝ) + 1) / (n : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hm_pos hn_pos]; push_cast
      have h1 : 3 * (6 * Cslice + 1) ≤ C := by dsimp only [C]; linarith only [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
      have hnn : 0 ≤ (6 * Cslice + 1) * ((Qfn.natDegree : ℝ) + 1) := by positivity
      calc (6 * Cslice + 1) * ((Qfn.natDegree : ℝ) + 1) * (n : ℝ)
          ≤ (6 * Cslice + 1) * ((Qfn.natDegree : ℝ) + 1) * (3 * (m : ℝ)) := mul_le_mul_of_nonneg_left hn_le_3m hnn
        _ = 3 * (6 * Cslice + 1) * ((Qfn.natDegree : ℝ) + 1) * (m : ℝ) := by ring
        _ ≤ C * ((Qfn.natDegree : ℝ) + 1) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hm_pos.le
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hkm : k = m := by omega
      subst hkm
      have heq : n = 2 * m := by omega
      rw [heq]
      refine (ap_even_case_bound hL hinj hQ htriv.1 hM0_ge htriv.2 hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20 rfl).trans ?_
      rw [← heq]; exact hscale
    · have hkm : k = m := by omega
      subst hkm
      have heq : n = 2 * m + 1 := by omega
      rw [heq]
      have hodd := ap_odd_case_bound (a := a) hL hinj hQ htriv.1 hM0_ge htriv.2 hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20
      have hle6 : Cslice * ((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (6 * Cslice + 1) * ((Qfn.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hCslice_nn, Nat.cast_nonneg (α := ℝ) (Qfn.natDegree + 1)]) hm_pos.le
      refine (hodd.trans hle6).trans ?_
      rw [← heq]; exact hscale

end Char2Chowla.Part25c2
