import Char2Chowla.Part31b2DilatedGaugeAndCRTFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Part 31c1: Shared Dilated Bad-Modulus Infrastructure, Coprime Reduction,
-- Sub-Box Averaging, and Step 1 (Odd & Even) Good-Row O(1/m^3) Bounds over K[X].

namespace Char2Chowla.Part31c1

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part31a
open Char2Chowla.Part31b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Coprime Reduction & Degree Bounds for `c_i * G + w_i` -/

/-- Monic gcd of `c_i` and `w_i` (monic whenever `c_i ≠ 0`). -/
noncomputable def dilGcdK (c_i w_i : K[X]) : K[X] :=
  monicizePolyK (EuclideanDomain.gcd c_i w_i)

/-- Coprime-reduced dilation `c_i' = c_i /ₘ gcd(c_i, w_i)`. -/
noncomputable def copDilK (c_i w_i : K[X]) : K[X] :=
  c_i /ₘ dilGcdK c_i w_i

/-- Coprime-reduced shift `w_i' = w_i /ₘ gcd(c_i, w_i)`. -/
noncomputable def copShiftK (c_i w_i : K[X]) : K[X] :=
  w_i /ₘ dilGcdK c_i w_i

/-- Coprime-reduced linear form `c_i' * G + w_i'`. -/
noncomputable def copPartPolyK (c_i w_i G : K[X]) : K[X] :=
  copDilK c_i w_i * G + copShiftK c_i w_i

omit [Fintype K] [CharP K 2] in
theorem dilGcdK_props {c_i : K[X]} (hc : c_i.Monic) (w_i : K[X]) :
    (dilGcdK c_i w_i).Monic ∧
    dilGcdK c_i w_i ∣ c_i ∧
    dilGcdK c_i w_i ∣ w_i ∧
    (dilGcdK c_i w_i).natDegree ≤ c_i.natDegree ∧
    (copDilK c_i w_i).Monic ∧
    (copDilK c_i w_i).natDegree ≤ c_i.natDegree ∧
    dilGcdK c_i w_i * copDilK c_i w_i = c_i ∧
    dilGcdK c_i w_i * copShiftK c_i w_i = w_i ∧
    IsCoprime (copDilK c_i w_i) (copShiftK c_i w_i) := by
  set g0 := EuclideanDomain.gcd c_i w_i
  have hg0_ne : g0 ≠ 0 := fun h0 => hc.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left c_i w_i))
  have hgm : (dilGcdK c_i w_i).Monic := monicizePolyK_monic hg0_ne
  have hg_dvd_c : dilGcdK c_i w_i ∣ c_i := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left c_i w_i
    refine ⟨Polynomial.C g0.leadingCoeff * q, ?_⟩
    calc c_i = g0 * q := hq
      _ = Polynomial.C (g0.leadingCoeff⁻¹ * g0.leadingCoeff) * (g0 * q) := by
            rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne), map_one, one_mul]
      _ = (Polynomial.C g0.leadingCoeff⁻¹ * g0) * (Polynomial.C g0.leadingCoeff * q) := by rw [map_mul]; ring
      _ = dilGcdK c_i w_i * (Polynomial.C g0.leadingCoeff * q) := rfl
  have hg_dvd_w : dilGcdK c_i w_i ∣ w_i := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right c_i w_i
    refine ⟨Polynomial.C g0.leadingCoeff * q, ?_⟩
    calc w_i = g0 * q := hq
      _ = Polynomial.C (g0.leadingCoeff⁻¹ * g0.leadingCoeff) * (g0 * q) := by
            rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne), map_one, one_mul]
      _ = (Polynomial.C g0.leadingCoeff⁻¹ * g0) * (Polynomial.C g0.leadingCoeff * q) := by rw [map_mul]; ring
      _ = dilGcdK c_i w_i * (Polynomial.C g0.leadingCoeff * q) := rfl
  have hfac_c : dilGcdK c_i w_i * copDilK c_i w_i = c_i := by
    have hdiv := Polynomial.modByMonic_add_div c_i (dilGcdK c_i w_i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hg_dvd_c, zero_add] at hdiv
  have hfac_w : dilGcdK c_i w_i * copShiftK c_i w_i = w_i := by
    have hdiv := Polynomial.modByMonic_add_div w_i (dilGcdK c_i w_i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hg_dvd_w, zero_add] at hdiv
  have hc'_ne : copDilK c_i w_i ≠ 0 := fun h0 => hc.ne_zero (by rw [← hfac_c, h0, mul_zero])
  have hc'_mon : (copDilK c_i w_i).Monic := by
    have hl := congrArg Polynomial.leadingCoeff hfac_c
    rw [Polynomial.leadingCoeff_mul, hgm.leadingCoeff, one_mul, hc.leadingCoeff] at hl
    exact hl
  have hdeg_g : (dilGcdK c_i w_i).natDegree ≤ c_i.natDegree :=
    Polynomial.natDegree_le_of_dvd hg_dvd_c hc.ne_zero
  have hdeg_c' : (copDilK c_i w_i).natDegree ≤ c_i.natDegree :=
    Polynomial.natDegree_le_of_dvd ⟨dilGcdK c_i w_i, by rw [mul_comm, hfac_c]⟩ hc.ne_zero
  have hcop : IsCoprime (copDilK c_i w_i) (copShiftK c_i w_i) := by
    set a := EuclideanDomain.gcdA c_i w_i
    set b := EuclideanDomain.gcdB c_i w_i
    have hbez : g0 = c_i * a + w_i * b := EuclideanDomain.gcd_eq_gcd_ab c_i w_i
    refine ⟨Polynomial.C g0.leadingCoeff⁻¹ * a, Polynomial.C g0.leadingCoeff⁻¹ * b, ?_⟩
    apply mul_left_cancel₀ hgm.ne_zero
    rw [mul_one, mul_add]
    have h1 : dilGcdK c_i w_i * (Polynomial.C g0.leadingCoeff⁻¹ * a * copDilK c_i w_i) =
        Polynomial.C g0.leadingCoeff⁻¹ * (c_i * a) := by
      calc dilGcdK c_i w_i * (Polynomial.C g0.leadingCoeff⁻¹ * a * copDilK c_i w_i)
          = Polynomial.C g0.leadingCoeff⁻¹ * ((dilGcdK c_i w_i * copDilK c_i w_i) * a) := by ring
        _ = Polynomial.C g0.leadingCoeff⁻¹ * (c_i * a) := by rw [hfac_c]
    have h2 : dilGcdK c_i w_i * (Polynomial.C g0.leadingCoeff⁻¹ * b * copShiftK c_i w_i) =
        Polynomial.C g0.leadingCoeff⁻¹ * (w_i * b) := by
      calc dilGcdK c_i w_i * (Polynomial.C g0.leadingCoeff⁻¹ * b * copShiftK c_i w_i)
          = Polynomial.C g0.leadingCoeff⁻¹ * ((dilGcdK c_i w_i * copShiftK c_i w_i) * b) := by ring
        _ = Polynomial.C g0.leadingCoeff⁻¹ * (w_i * b) := by rw [hfac_w]
    rw [h1, h2, ← mul_add, ← hbez]; rfl
  exact ⟨hgm, hg_dvd_c, hg_dvd_w, hdeg_g, hc'_mon, hdeg_c', hfac_c, hfac_w, hcop⟩

omit [Fintype K] [CharP K 2] in
theorem dil_eq_gcd_mul_copPart {c_i : K[X]} (hc : c_i.Monic) (w_i G : K[X]) :
    c_i * G + w_i = dilGcdK c_i w_i * copPartPolyK c_i w_i G := by
  have hp := dilGcdK_props hc w_i
  unfold copPartPolyK
  rw [mul_add, ← mul_assoc, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1]

omit [Fintype K] [CharP K 2] in
theorem sqfullPartK_mul_natDegree_le {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    (sqfullPartK (A * B)).natDegree ≤ 2 * A.natDegree + (sqfullPartK B).natDegree := by
  have hAB : A * B ≠ 0 := mul_ne_zero hA hB
  set S := (irredSuppK (A * B)).filter (fun P => 2 ≤ multK (A * B) P)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  have hdeg_AB : (sqfullPartK (A * B)).natDegree = ∑ P ∈ S, multK (A * B) P * P.natDegree := by
    unfold sqfullPartK
    rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (hSmon P hP).pow _)]
    exact Finset.sum_congr rfl (fun P hP => (hSmon P hP).natDegree_pow _)
  have hAdeg : (∑ P ∈ irredSuppK A, multK A P * P.natDegree) ≤ A.natDegree := by
    have hAm : (monicizePolyK A).Monic := monicizePolyK_monic hA
    have hnd : (monicizePolyK A).natDegree = A.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA))
    rw [← hnd]
    conv_rhs => rw [monic_eq_prod_irredSuppK hAm]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK hP).pow _)]
    have hir : irredSuppK (monicizePolyK A) = irredSuppK A :=
      irredSuppK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA)) A
    have hmt : ∀ P, multK (monicizePolyK A) P = multK A P := fun P =>
      multK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA)) A P
    rw [hir]
    exact le_of_eq (Finset.sum_congr rfl (fun P hP => by
      rw [hmt P, (monic_of_mem_irredSuppK hP).natDegree_pow]))
  set SB := (irredSuppK B).filter (fun P => 2 ≤ multK B P)
  have hBdeg : (sqfullPartK B).natDegree = ∑ P ∈ SB, multK B P * P.natDegree := by
    unfold sqfullPartK
    rw [Polynomial.natDegree_prod_of_monic SB _ (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)]
    exact Finset.sum_congr rfl (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).natDegree_pow _)
  have hpt : ∀ P ∈ S, multK (A * B) P * P.natDegree ≤
      (if P ∈ irredSuppK A then 2 * multK A P * P.natDegree else 0) +
      (if P ∈ SB then multK B P * P.natDegree else 0) := fun P hP => by
    have hm := (Finset.mem_filter.mp hP).2
    rw [multK_mul hA hB] at hm ⊢
    by_cases hPA : P ∈ irredSuppK A
    · rw [ite_eq_left hPA]
      have hposA : 1 ≤ multK A P := multK_pos_of_mem_irredSuppK hPA
      by_cases hPB : P ∈ SB
      · rw [ite_eq_left hPB]; nlinarith
      · rw [ite_eq_right hPB]
        have hBle1 : multK B P ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hPmem : P ∈ irredSuppK B :=
            Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < multK B P; omega))
          exact hPB (Finset.mem_filter.mpr ⟨hPmem, hgt⟩)
        nlinarith
    · rw [ite_eq_right hPA, zero_add]
      have hA0 : multK A P = 0 := Multiset.count_eq_zero.mpr (fun h => hPA (Multiset.mem_toFinset.mpr h))
      have hPB : P ∈ SB := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < multK B P; omega)), by omega⟩
      rw [ite_eq_left hPB, hA0, zero_add]
  rw [hdeg_AB, hBdeg]
  calc ∑ P ∈ S, multK (A * B) P * P.natDegree
      ≤ ∑ P ∈ S, ((if P ∈ irredSuppK A then 2 * multK A P * P.natDegree else 0) +
          (if P ∈ SB then multK B P * P.natDegree else 0)) := Finset.sum_le_sum hpt
    _ = (∑ P ∈ S.filter (· ∈ irredSuppK A), 2 * multK A P * P.natDegree) +
        (∑ P ∈ S.filter (· ∈ SB), multK B P * P.natDegree) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    _ ≤ (∑ P ∈ irredSuppK A, 2 * multK A P * P.natDegree) +
        (∑ P ∈ SB, multK B P * P.natDegree) :=
        Nat.add_le_add
          (Finset.sum_le_sum_of_subset (fun _ h => (Finset.mem_filter.mp h).2))
          (Finset.sum_le_sum_of_subset (fun _ h => (Finset.mem_filter.mp h).2))
    _ ≤ 2 * A.natDegree + ∑ P ∈ SB, multK B P * P.natDegree := by
        refine Nat.add_le_add_right ?_ _
        have h2 : (∑ P ∈ irredSuppK A, 2 * multK A P * P.natDegree) =
            2 * ∑ P ∈ irredSuppK A, multK A P * P.natDegree := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h2]; exact Nat.mul_le_mul_left 2 hAdeg

omit [Fintype K] [CharP K 2] in
theorem j0SmoothSqfK_mul_natDegree_le {j₀ : ℕ} {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    (j0SmoothSqfK j₀ (A * B)).natDegree ≤ A.natDegree + (j0SmoothSqfK j₀ B).natDegree := by
  set S := (irredSuppK (sqfreePartK (A * B))).filter (fun P => P.natDegree ≤ j₀)
  set SB := (irredSuppK (sqfreePartK B)).filter (fun P => P.natDegree ≤ j₀)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  have hSBmon : ∀ P ∈ SB, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  have hdeg_AB : (j0SmoothSqfK j₀ (A * B)).natDegree = ∑ P ∈ S, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S _ hSmon
  have hdeg_B : (j0SmoothSqfK j₀ B).natDegree = ∑ P ∈ SB, P.natDegree :=
    Polynomial.natDegree_prod_of_monic SB _ hSBmon
  have hsub : S ⊆ irredSuppK A ∪ SB := fun P hP => by
    obtain ⟨hPsf, hPj⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPAB, hm1⟩ := mem_irredSuppK_sqfreePartK.mp hPsf
    rw [multK_mul hA hB] at hm1
    by_cases hPA : P ∈ irredSuppK A
    · exact Finset.mem_union_left _ hPA
    · have hA0 : multK A P = 0 := Multiset.count_eq_zero.mpr (fun h => hPA (Multiset.mem_toFinset.mpr h))
      have hB1 : multK B P = 1 := by omega
      have hPB : P ∈ irredSuppK B :=
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < multK B P; omega))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_irredSuppK_sqfreePartK.mpr ⟨hPB, hB1⟩, hPj⟩)
  have hAdeg : (∑ P ∈ irredSuppK A, P.natDegree) ≤ A.natDegree := by
    have hAm := monicizePolyK_monic hA
    have hdvd : (∏ P ∈ irredSuppK A, P) ∣ monicizePolyK A :=
      (prod_monic_primes_dvd_iff_K (fun _ h => monic_of_mem_irredSuppK h)
        (fun _ h => prime_of_mem_irredSuppK h) _).mpr (fun P hP => by
          have h1 := ((mem_irredSuppK_iff hA).mp hP).2.2
          exact dvd_trans h1 (dvd_monicizePolyK A))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hAm.ne_zero
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ h => monic_of_mem_irredSuppK h),
      monicizePolyK, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA))] at hle
    exact hle
  rw [hdeg_AB, hdeg_B]
  calc ∑ P ∈ S, P.natDegree
      ≤ ∑ P ∈ irredSuppK A ∪ SB, P.natDegree := Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ P ∈ irredSuppK A, P.natDegree) + ∑ P ∈ SB, P.natDegree :=
        (Nat.le_add_right _ _).trans_eq Finset.sum_union_inter
    _ ≤ A.natDegree + ∑ P ∈ SB, P.natDegree := Nat.add_le_add_right hAdeg _

/-! ## §2. Shared Dilated Base Bad Modulus & Bad-Band Predicates -/

/-- Shared monic base bad modulus containing `X`, all `c i`, all nonzero `c j * v i + c i * v j`,
and all nonzero `c j * u i + c i * u j`. -/
noncomputable def dilBaseBadModK {L : ℕ} (c a : Fin L → K[X]) : K[X] :=
  Polynomial.X * (∏ i : Fin L, c i) *
  (∏ p ∈ ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter
      (fun p => c p.2 * split1K (a p.1) + c p.1 * split1K (a p.2) ≠ 0),
    monicizePolyK (c p.2 * split1K (a p.1) + c p.1 * split1K (a p.2))) *
  (∏ p ∈ ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter
      (fun p => c p.2 * split0K (a p.1) + c p.1 * split0K (a p.2) ≠ 0),
    monicizePolyK (c p.2 * split0K (a p.1) + c p.1 * split0K (a p.2)))

theorem dilBaseBadModK_props {L k H_a : ℕ} {c a : Fin L → K[X]}
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a) :
    (dilBaseBadModK c a).Monic ∧
    (dilBaseBadModK c a).natDegree ≤ 1 + L * k + 2 * L ^ 2 * (k + H_a) ∧
    Polynomial.X ∣ dilBaseBadModK c a ∧
    (∀ i, c i ∣ dilBaseBadModK c a) ∧
    (∀ i j, c j * split1K (a i) + c i * split1K (a j) ≠ 0 →
      c j * split1K (a i) + c i * split1K (a j) ∣ dilBaseBadModK c a) ∧
    (∀ i j, c j * split0K (a i) + c i * split0K (a j) ≠ 0 →
      c j * split0K (a i) + c i * split0K (a j) ∣ dilBaseBadModK c a) := by
  have hsp_le : ∀ i, (split0K (a i)).natDegree ≤ H_a ∧ (split1K (a i)).natDegree ≤ H_a := fun i => by
    have hsp := frobenius_split_exists_K (a i)
    have h0 : (split0K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases h0 : split0K (a i) = 0
      · simp [h0]
      · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
          have hc0 : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
            have := coeff_split0K (a i) (split0K (a i)).natDegree
            intro hz; rw [hz, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr h0 this
          exact Polynomial.le_natDegree_of_ne_zero hc0
        omega
    have h1 : (split1K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases h1 : split1K (a i) = 0
      · simp [h1]
      · have hle : 2 * (split1K (a i)).natDegree + 1 ≤ (a i).natDegree := by
          have hc1 : (a i).coeff (2 * (split1K (a i)).natDegree + 1) ≠ 0 := by
            have := coeff_split1K (a i) (split1K (a i)).natDegree
            intro hz; rw [hz, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr h1 this
          exact Polynomial.le_natDegree_of_ne_zero hc1
        omega
    exact ⟨h0.trans (ha i), h1.trans (ha i)⟩
  set Sv := ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter
    (fun p => c p.2 * split1K (a p.1) + c p.1 * split1K (a p.2) ≠ 0)
  set Su := ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter
    (fun p => c p.2 * split0K (a p.1) + c p.1 * split0K (a p.2) ≠ 0)
  have hmc : (∏ i : Fin L, c i).Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => (hc i).1)
  have hmv : (∏ p ∈ Sv, monicizePolyK (c p.2 * split1K (a p.1) + c p.1 * split1K (a p.2))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun p hp => monicizePolyK_monic (Finset.mem_filter.mp hp).2)
  have hmu : (∏ p ∈ Su, monicizePolyK (c p.2 * split0K (a p.1) + c p.1 * split0K (a p.2))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun p hp => monicizePolyK_monic (Finset.mem_filter.mp hp).2)
  have hmon : (dilBaseBadModK c a).Monic := ((Polynomial.monic_X.mul hmc).mul hmv).mul hmu
  have hdeg_c : (∏ i : Fin L, c i).natDegree ≤ L * k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (hc i).1)]
    calc ∑ i : Fin L, (c i).natDegree ≤ ∑ _i : Fin L, k := Finset.sum_le_sum (fun i _ => (hc i).2)
      _ = L * k := by simp
  have hdeg_v : (∏ p ∈ Sv, monicizePolyK (c p.2 * split1K (a p.1) + c p.1 * split1K (a p.2))).natDegree ≤
      L ^ 2 * (k + H_a) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun p hp => monicizePolyK_monic (Finset.mem_filter.mp hp).2)]
    calc _ ≤ ∑ _p ∈ Sv, (k + H_a) := Finset.sum_le_sum (fun p hp => by
          unfold monicizePolyK
          refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_))
          · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hc p.2).2 (hsp_le p.1).2)
          · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hc p.1).2 (hsp_le p.2).2))
      _ = Sv.card * (k + H_a) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L ^ 2 * (k + H_a) := Nat.mul_le_mul_right _ (by
          calc Sv.card ≤ ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = L ^ 2 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, sq])
  have hdeg_u : (∏ p ∈ Su, monicizePolyK (c p.2 * split0K (a p.1) + c p.1 * split0K (a p.2))).natDegree ≤
      L ^ 2 * (k + H_a) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun p hp => monicizePolyK_monic (Finset.mem_filter.mp hp).2)]
    calc _ ≤ ∑ _p ∈ Su, (k + H_a) := Finset.sum_le_sum (fun p hp => by
          unfold monicizePolyK
          refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_))
          · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hc p.2).2 (hsp_le p.1).1)
          · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hc p.1).2 (hsp_le p.2).1))
      _ = Su.card * (k + H_a) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L ^ 2 * (k + H_a) := Nat.mul_le_mul_right _ (by
          calc Su.card ≤ ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = L ^ 2 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, sq])
  have hdeg : (dilBaseBadModK c a).natDegree ≤ 1 + L * k + 2 * L ^ 2 * (k + H_a) := by
    unfold dilBaseBadModK
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X * (∏ i : Fin L, c i) *
      (∏ p ∈ Sv, monicizePolyK (c p.2 * split1K (a p.1) + c p.1 * split1K (a p.2))))
      (q := ∏ p ∈ Su, monicizePolyK (c p.2 * split0K (a p.1) + c p.1 * split0K (a p.2)))
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.X * ∏ i : Fin L, c i)
      (q := ∏ p ∈ Sv, monicizePolyK (c p.2 * split1K (a p.1) + c p.1 * split1K (a p.2)))
    have h3 := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := ∏ i : Fin L, c i)
    rw [Polynomial.natDegree_X] at h3
    linarith
  refine ⟨hmon, hdeg, ?_, ?_, ?_, ?_⟩
  · unfold dilBaseBadModK; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · intro i; unfold dilBaseBadModK
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _) _
  · intro i j hne; unfold dilBaseBadModK
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (dvd_monicizePolyK _) ?_) _) _
    exact Finset.dvd_prod_of_mem (a := (i, j)) _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩)
  · intro i j hne; unfold dilBaseBadModK
    refine dvd_mul_of_dvd_right (dvd_trans (dvd_monicizePolyK _) ?_) _
    exact Finset.dvd_prod_of_mem (a := (i, j)) _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩)

/-- Bad-bands predicate on a single coprime-reduced polynomial `M = copPartPolyK c_i w_i G`. -/
def isBadDilBandsK (j₀ hstar D₀ top_lo top_hi mid_lo mid_hi : ℕ) (M : K[X]) : Prop :=
  hstar < (sqfullPartK M).natDegree ∨
  D₀ < (j0SmoothSqfK j₀ M).natDegree ∨
  (∃ P ∈ irredSuppK M, top_lo ≤ P.natDegree ∧ P.natDegree ≤ top_hi) ∨
  (∃ P ∈ irredSuppK M, mid_lo ≤ P.natDegree ∧ P.natDegree ≤ mid_hi)

/-- Bad even-degree row `G₁ ∈ degreeLT K m`. -/
def isBadDilRowEvenK {L : ℕ} (c a : Fin L → K[X]) (m κ₀ j₁ K_gap hstar D₀ k : ℕ) (G₁ : K[X]) : Prop :=
  G₁ = 0 ∨ G₁.natDegree < m - κ₀ ∨
  ∃ i : Fin L, isBadDilBandsK j₁ hstar D₀ (m - 2 * κ₀ - K_gap) (m + k)
    ((m - 2 * κ₀ - K_gap) / 2) ((m + 1) / 2) (copPartPolyK (c i) (split1K (a i)) G₁)

/-- Bad odd-degree row `G₁ ∈ MonicDegK K m`. -/
def isBadDilRowOddK {L : ℕ} (c a : Fin L → K[X]) (m j₁ K_gap hstar D₀ k : ℕ) (G₁ : K[X]) : Prop :=
  ∃ i : Fin L, isBadDilBandsK j₁ hstar D₀ (m + 1 - K_gap) (m + k)
    ((m + 1 - K_gap) / 2) ((m + 2) / 2) (copPartPolyK (c i) (split1K (a i)) G₁)

/-- Bad even-degree column `G₀ ∈ MonicDegK K m`. -/
def isBadDilColEvenK {L : ℕ} (c a : Fin L → K[X]) (m j₂ K_gap hstar D₀ k : ℕ) (G₀ : K[X]) : Prop :=
  ∃ i : Fin L, isBadDilBandsK j₂ hstar D₀ (m - 1 - K_gap) (m + k)
    ((m - 1 - K_gap) / 2) (m / 2) (copPartPolyK (c i) (split0K (a i)) G₀)

/-- Bad odd-degree column `G₀ ∈ degreeLT K (m + 1)`. -/
def isBadDilColOddK {L : ℕ} (c a : Fin L → K[X]) (m κ₀ j₂ K_gap hstar D₀ k : ℕ) (G₀ : K[X]) : Prop :=
  G₀ = 0 ∨ G₀.natDegree < m + 1 - κ₀ ∨
  ∃ i : Fin L, isBadDilBandsK j₂ hstar D₀ (m - 2 * κ₀ - K_gap) (m + k)
    ((m - 2 * κ₀ - K_gap) / 2) ((m + 1) / 2) (copPartPolyK (c i) (split0K (a i)) G₀)

/-- Bad cross-GCD predicate on a pair `(G₀, G₀')` for Step 2 T-dual. -/
def HasBadDilCrossGcdK {L : ℕ} (c a : Fin L → K[X]) (D_cr : ℕ) (G₀ G₀' : K[X]) : Prop :=
  ∃ i j : Fin L,
    D_cr < (monicizePolyK (EuclideanDomain.gcd
      (copPartPolyK (c i) (split0K (a i)) G₀)
      (copPartPolyK (c j) (split0K (a j)) G₀'))).natDegree

/-! ## §3. Generic Large-Prime Sum Lower Bound & Sub-Box Averaging -/

omit [Fintype K] [CharP K 2] in
/-- For any monic `M₀` whose squarefull and `≤ j₀` squarefree primes divide `R`,
`M₀.natDegree ≤ 2 * R.natDegree + ∑ P ∈ S_lp, P.natDegree`. -/
theorem largePrimes_sum_ge_of_one_conductor {M₀ R : K[X]} {S_lp : Finset K[X]}
    (hM₀ : M₀.Monic) (hRm : R.Monic) (hsqfR : sqfullPartK M₀ ∣ R)
    (hcov : ∀ P ∈ irredSuppK (sqfreePartK M₀), P ∣ R ∨ P ∈ S_lp) :
    M₀.natDegree ≤ 2 * R.natDegree + ∑ P ∈ S_lp, P.natDegree := by
  have hfac := monic_eq_sqfreePartK_mul_sqfullPartK hM₀
  have hdeg_split : M₀.natDegree = (sqfreePartK M₀).natDegree + (sqfullPartK M₀).natDegree := by
    conv_lhs => rw [hfac]
    exact Polynomial.natDegree_mul (sqfreePartK_monic M₀).ne_zero (sqfullPartK_monic M₀).ne_zero
  have hsqf_le : (sqfullPartK M₀).natDegree ≤ R.natDegree :=
    Polynomial.natDegree_le_of_dvd hsqfR hRm.ne_zero
  set U := irredSuppK (sqfreePartK M₀)
  have hUmon : ∀ P ∈ U, P.Monic := fun P hP => monic_of_mem_irredSuppK hP
  have hUpr : ∀ P ∈ U, Prime P := fun P hP => prime_of_mem_irredSuppK hP
  have hdeg_U : (sqfreePartK M₀).natDegree = ∑ P ∈ U, P.natDegree := by
    have hprod_eq : sqfreePartK M₀ = ∏ P ∈ U, P := by
      have hU_eq : U = (irredSuppK M₀).filter (fun P => multK M₀ P = 1) := by
        ext P; simp only [U, Finset.mem_filter]; exact mem_irredSuppK_sqfreePartK
      rw [hU_eq]; rfl
    conv_lhs => rw [hprod_eq]
    exact Polynomial.natDegree_prod_of_monic U _ hUmon
  set UR := U.filter (fun P => P ∣ R)
  have hUR_le : (∑ P ∈ UR, P.natDegree) ≤ R.natDegree := by
    have hdvd : (∏ P ∈ UR, P) ∣ R :=
      (prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (Finset.mem_filter.mp hP).1)
        (fun P hP => hUpr P (Finset.mem_filter.mp hP).1) R).mpr (fun P hP => (Finset.mem_filter.mp hP).2)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hRm.ne_zero
    rwa [Polynomial.natDegree_prod_of_monic UR _ (fun P hP => hUmon P (Finset.mem_filter.mp hP).1)] at hle
  have hUnotR_sub : U.filter (fun P => ¬ (P ∣ R)) ⊆ S_lp := fun P hP => by
    have hm := Finset.mem_filter.mp hP
    exact (hcov P hm.1).resolve_left hm.2
  have hsum_U : (∑ P ∈ U, P.natDegree) ≤ R.natDegree + ∑ P ∈ S_lp, P.natDegree := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun P => P ∣ R)]
    exact Nat.add_le_add hUR_le (Finset.sum_le_sum_of_subset hUnotR_sub)
  omega

/-- Averaging a sum over `MonicDegK K m` by sub-boxes `G_base + frobNormMapK x` of size `mBox`. -/
theorem abs_sum_monicDegK_le_subBox_avg_31c {m mBox : ℕ} (hmBox : mBox ≤ m)
    (g : K[X] → ℤ) (B : ℝ)
    (hsub : ∀ G_base : MonicDegK K m,
      (|∑ x ∈ subBoxK ((mBox + 1) / 2) (mBox / 2) 0, g (G_base.1 + frobNormMapK x)| : ℝ) ≤
        B * (qK K : ℝ) ^ mBox) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (|∑ G : MonicDegK K m, g G.1| : ℝ) / (qK K : ℝ) ^ m ≤ B := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K mBox) := fintypeDegreeLTK K mBox
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set α := (mBox + 1) / 2; set β := mBox / 2
  have hαβ : α + β = mBox := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hsub_degLT : ∀ G_base : MonicDegK K m,
      (∑ x ∈ subBoxK α β 0, g (G_base.1 + frobNormMapK x)) =
        ∑ rem : Polynomial.degreeLT K mBox, g (G_base.1 + rem.1) := fun G_base => by
    refine Finset.sum_bij (fun x hx => ⟨frobNormMapK x, by
      rwa [← hαβ, ← mem_subBoxK_zero_iff_frobNormMapK_mem hbal]⟩) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ heq => frobNormMapK_injective (congrArg Subtype.val heq))
      (fun rem _ => ⟨splitPairK rem.1,
        (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr (by rw [frobNormMapK_splitPairK, hαβ]; exact rem.2),
        Subtype.ext (frobNormMapK_splitPairK rem.1)⟩)
      (fun _ _ => rfl)
  have hshift_eq : ∀ rem : Polynomial.degreeLT K mBox,
      (∑ G_base : MonicDegK K m, g (G_base.1 + rem.1)) = ∑ G : MonicDegK K m, g G.1 := fun rem => by
    have hrem_lt : rem.1.degree < (m : WithBot ℕ) :=
      lt_of_lt_of_le (Polynomial.mem_degreeLT.mp rem.2) (WithBot.coe_le_coe.mpr hmBox)
    refine Finset.sum_bij (fun G _ => ⟨G.1 + rem.1,
      G.2.1.add_of_left (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt),
      by rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt
          (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt)), G.2.2]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun G₁ _ G₂ _ heq => Subtype.ext (add_right_cancel (congrArg Subtype.val heq)))
      (fun G _ => ⟨⟨G.1 + rem.1,
        G.2.1.add_of_left (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt),
        by rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt
            (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt)), G.2.2]⟩,
        Finset.mem_univ _, Subtype.ext (by change G.1 + rem.1 + rem.1 = G.1; rw [add_assoc, add_self_polyK, add_zero])⟩)
      (fun _ _ => rfl)
  have hdouble : (qK K : ℝ) ^ mBox * (∑ G : MonicDegK K m, (g G.1 : ℝ)) =
      ∑ G_base : MonicDegK K m, ∑ x ∈ subBoxK α β 0, (g (G_base.1 + frobNormMapK x) : ℝ) := by
    have h1 : ∑ G_base : MonicDegK K m, ∑ x ∈ subBoxK α β 0, (g (G_base.1 + frobNormMapK x) : ℝ) =
        ∑ rem : Polynomial.degreeLT K mBox, ∑ G_base : MonicDegK K m, (g (G_base.1 + rem.1) : ℝ) := by
      have hc : ∀ G_base : MonicDegK K m,
          (∑ x ∈ subBoxK α β 0, (g (G_base.1 + frobNormMapK x) : ℝ)) =
            ∑ rem : Polynomial.degreeLT K mBox, (g (G_base.1 + rem.1) : ℝ) := fun G_base => by
        have := congrArg (fun z : ℤ => (z : ℝ)) (hsub_degLT G_base)
        simpa only [Int.cast_sum] using this
      simp_rw [hc]; exact Finset.sum_comm
    rw [h1]
    have hc2 : ∀ rem : Polynomial.degreeLT K mBox,
        (∑ G_base : MonicDegK K m, (g (G_base.1 + rem.1) : ℝ)) = ∑ G : MonicDegK K m, (g G.1 : ℝ) := fun rem => by
      have := congrArg (fun z : ℤ => (z : ℝ)) (hshift_eq rem)
      simpa only [Int.cast_sum] using this
    simp_rw [hc2, Finset.sum_const, Finset.card_univ, card_degreeLTK, nsmul_eq_mul]
    push_cast; rfl
  have hbound : (qK K : ℝ) ^ mBox * |(∑ G : MonicDegK K m, (g G.1 : ℝ))| ≤
      (qK K : ℝ) ^ m * (B * (qK K : ℝ) ^ mBox) := by
    conv_lhs => rw [← abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ mBox), ← abs_mul, hdouble]
    calc _ ≤ ∑ G_base : MonicDegK K m, |(∑ x ∈ subBoxK α β 0, (g (G_base.1 + frobNormMapK x) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _G_base : MonicDegK K m, B * (qK K : ℝ) ^ mBox := Finset.sum_le_sum (fun G_base _ => hsub G_base)
      _ = (qK K : ℝ) ^ m * (B * (qK K : ℝ) ^ mBox) := by
          rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul]; push_cast; rfl
  rw [div_le_iff₀ (by positivity)]
  have hpos_mb : (0 : ℝ) < (qK K : ℝ) ^ mBox := by positivity
  nlinarith

/-- Averaging a sum over `MonicDegK K m` by `X`-shifted sub-boxes `G_base + X * frobNormMapK x` (used in Step 2 Odd). -/
theorem abs_sum_monicDegK_le_X_subBox_avg_31c {m mBox : ℕ} (hmBox : mBox + 1 ≤ m)
    (g : K[X] → ℤ) (B : ℝ)
    (hsub : ∀ G_base : MonicDegK K m,
      (|∑ x ∈ subBoxK ((mBox + 1) / 2) (mBox / 2) 0, g (G_base.1 + Polynomial.X * frobNormMapK x)| : ℝ) ≤
        B * (qK K : ℝ) ^ mBox) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (|∑ G : MonicDegK K m, g G.1| : ℝ) / (qK K : ℝ) ^ m ≤ B := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K mBox) := fintypeDegreeLTK K mBox
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set α := (mBox + 1) / 2; set β := mBox / 2
  have hαβ : α + β = mBox := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hsub_degLT : ∀ G_base : MonicDegK K m,
      (∑ x ∈ subBoxK α β 0, g (G_base.1 + Polynomial.X * frobNormMapK x)) =
        ∑ rem : Polynomial.degreeLT K mBox, g (G_base.1 + Polynomial.X * rem.1) := fun G_base => by
    refine Finset.sum_bij (fun x hx => ⟨frobNormMapK x, by
      rwa [← hαβ, ← mem_subBoxK_zero_iff_frobNormMapK_mem hbal]⟩) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ heq => frobNormMapK_injective (congrArg Subtype.val heq))
      (fun rem _ => ⟨splitPairK rem.1,
        (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr (by rw [frobNormMapK_splitPairK, hαβ]; exact rem.2),
        Subtype.ext (frobNormMapK_splitPairK rem.1)⟩)
      (fun _ _ => rfl)
  have hshift_eq : ∀ rem : Polynomial.degreeLT K mBox,
      (∑ G_base : MonicDegK K m, g (G_base.1 + Polynomial.X * rem.1)) = ∑ G : MonicDegK K m, g G.1 := fun rem => by
    have hrem_lt : (Polynomial.X * rem.1).degree < (m : WithBot ℕ) := by
      by_cases h0 : rem.1 = 0
      · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
      · have hlt := natDegree_lt_of_mem_degreeLTK rem.2 h0
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero h0),
          Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
        exact_mod_cast (by omega : 1 + rem.1.natDegree < m)
    refine Finset.sum_bij (fun G _ => ⟨G.1 + Polynomial.X * rem.1,
      G.2.1.add_of_left (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt),
      by rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt
          (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt)), G.2.2]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun G₁ _ G₂ _ heq => Subtype.ext (add_right_cancel (congrArg Subtype.val heq)))
      (fun G _ => ⟨⟨G.1 + Polynomial.X * rem.1,
        G.2.1.add_of_left (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt),
        by rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt
            (by rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact hrem_lt)), G.2.2]⟩,
        Finset.mem_univ _, Subtype.ext (by
          change G.1 + Polynomial.X * rem.1 + Polynomial.X * rem.1 = G.1
          rw [add_assoc, add_self_polyK, add_zero])⟩)
      (fun _ _ => rfl)
  have hdouble : (qK K : ℝ) ^ mBox * (∑ G : MonicDegK K m, (g G.1 : ℝ)) =
      ∑ G_base : MonicDegK K m, ∑ x ∈ subBoxK α β 0, (g (G_base.1 + Polynomial.X * frobNormMapK x) : ℝ) := by
    have h1 : ∑ G_base : MonicDegK K m, ∑ x ∈ subBoxK α β 0, (g (G_base.1 + Polynomial.X * frobNormMapK x) : ℝ) =
        ∑ rem : Polynomial.degreeLT K mBox, ∑ G_base : MonicDegK K m, (g (G_base.1 + Polynomial.X * rem.1) : ℝ) := by
      have hc : ∀ G_base : MonicDegK K m,
          (∑ x ∈ subBoxK α β 0, (g (G_base.1 + Polynomial.X * frobNormMapK x) : ℝ)) =
            ∑ rem : Polynomial.degreeLT K mBox, (g (G_base.1 + Polynomial.X * rem.1) : ℝ) := fun G_base => by
        have := congrArg (fun z : ℤ => (z : ℝ)) (hsub_degLT G_base)
        simpa only [Int.cast_sum] using this
      simp_rw [hc]; exact Finset.sum_comm
    rw [h1]
    have hc2 : ∀ rem : Polynomial.degreeLT K mBox,
        (∑ G_base : MonicDegK K m, (g (G_base.1 + Polynomial.X * rem.1) : ℝ)) = ∑ G : MonicDegK K m, (g G.1 : ℝ) := fun rem => by
      have := congrArg (fun z : ℤ => (z : ℝ)) (hshift_eq rem)
      simpa only [Int.cast_sum] using this
    simp_rw [hc2, Finset.sum_const, Finset.card_univ, card_degreeLTK, nsmul_eq_mul]
    push_cast; rfl
  have hbound : (qK K : ℝ) ^ mBox * |(∑ G : MonicDegK K m, (g G.1 : ℝ))| ≤
      (qK K : ℝ) ^ m * (B * (qK K : ℝ) ^ mBox) := by
    conv_lhs => rw [← abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ mBox), ← abs_mul, hdouble]
    calc _ ≤ ∑ G_base : MonicDegK K m, |(∑ x ∈ subBoxK α β 0, (g (G_base.1 + Polynomial.X * frobNormMapK x) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _G_base : MonicDegK K m, B * (qK K : ℝ) ^ mBox := Finset.sum_le_sum (fun G_base _ => hsub G_base)
      _ = (qK K : ℝ) ^ m * (B * (qK K : ℝ) ^ mBox) := by
          rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul]; push_cast; rfl
  rw [div_le_iff₀ (by positivity)]
  have hpos_mb : (0 : ℝ) < (qK K : ℝ) ^ mBox := by positivity
  nlinarith

/-! ## §4. Dilated Step 1 Fibre Sums & Good-Row `O(1 / m^3)` Bounds -/

/-- Dilated even-degree fibre sum over `G₀ ∈ MonicDegK K m`. -/
noncomputable def dilEvenFibreSumK {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) (G₁ : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ G₀ : MonicDegK K m, ∏ i : Fin L,
    muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁ + split1K (a i)) ^ 2)

/-- Dilated odd-degree fibre sum over `G₀ ∈ degreeLT K (m + 1)`. -/
noncomputable def dilOddFibreSumK {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) (G₁ : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  ∑ G₀ : Polynomial.degreeLT K (m + 1), ∏ i : Fin L,
    muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁ + split1K (a i)) ^ 2)

/-- Full bad modulus for Step 1 (with scalar normalization `s_scal` of the conductors). -/
noncomputable def dilStep1BadModK {L : ℕ} (c a : Fin L → K[X]) (s_scal : K) (G₁ : K[X]) (j₁ : ℕ) : K[X] :=
  dilBaseBadModK c a *
  (∏ i : Fin L, sqfullPartK (Polynomial.C s_scal * (c i * G₁ + split1K (a i)))) *
  (∏ i : Fin L, j0SmoothSqfK j₁ (Polynomial.C s_scal * (c i * G₁ + split1K (a i))))

/-- Helper: Step 1 compatibility & pole separation modulo `dilBaseBadModK c a`. -/
theorem dil_step1_compat_and_sep {L : ℕ} {c a : Fin L → K[X]}
    (_hc : ∀ i, (c i).Monic)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    {s_scal : K} (hs0 : s_scal ≠ 0) (G₁ G₀_base : K[X])
    {R : K[X]} (hBaseR : dilBaseBadModK c a ∣ R)
    {P : K[X]} (_hPm : P.Monic) (hIrr : Irreducible P) (hPnR : ¬ (P ∣ R))
    {i₁ i₂ : Fin L}
    (hP1 : P ∣ Polynomial.C s_scal * (c i₁ * G₁ + split1K (a i₁)))
    (hP2 : P ∣ Polynomial.C s_scal * (c i₂ * G₁ + split1K (a i₂))) :
    (let _ : Fact (Irreducible P) := ⟨hIrr⟩
     let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
     let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
     dLocalK P (Polynomial.C s_scal * (c i₁ * G₁ + split1K (a i₁))) * etaLocalK P (Polynomial.C s_scal * c i₂) =
       dLocalK P (Polynomial.C s_scal * (c i₂ * G₁ + split1K (a i₂))) * etaLocalK P (Polynomial.C s_scal * c i₁)) ∧
    (i₁ ≠ i₂ → ¬ (P ∣ (Polynomial.C s_scal * c i₂) * (Polynomial.C s_scal * (c i₁ * G₀_base + split0K (a i₁))) +
      (Polynomial.C s_scal * c i₁) * (Polynomial.C s_scal * (c i₂ * G₀_base + split0K (a i₂))))) := by
  have hPpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have huC : IsUnit (Polynomial.C s_scal) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs0)
  have hP1' : P ∣ c i₁ * G₁ + split1K (a i₁) := (huC.dvd_mul_left).mp hP1
  have hP2' : P ∣ c i₂ * G₁ + split1K (a i₂) := (huC.dvd_mul_left).mp hP2
  have hcv_zero : c i₂ * split1K (a i₁) + c i₁ * split1K (a i₂) = 0 := by
    by_contra hne
    have hsum : c i₂ * split1K (a i₁) + c i₁ * split1K (a i₂) =
        c i₂ * (c i₁ * G₁ + split1K (a i₁)) + c i₁ * (c i₂ * G₁ + split1K (a i₂)) := by
      have h2p : (2 : K[X]) = 0 := two_eq_zero_polyK
      linear_combination -(c i₁ * c i₂ * G₁) * h2p
    have hPd : P ∣ c i₂ * split1K (a i₁) + c i₁ * split1K (a i₂) :=
      hsum ▸ dvd_add (dvd_mul_of_dvd_right hP1' _) (dvd_mul_of_dvd_right hP2' _)
    have hd_base : c i₂ * split1K (a i₁) + c i₁ * split1K (a i₂) ∣ dilBaseBadModK c a := by
      unfold dilBaseBadModK
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (dvd_monicizePolyK _) ?_) _) _
      exact Finset.dvd_prod_of_mem (a := (i₁, i₂)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩)
    exact hPnR (dvd_trans (dvd_trans hPd hd_base) hBaseR)
  have hM_rel : c i₂ * (c i₁ * G₁ + split1K (a i₁)) = c i₁ * (c i₂ * G₁ + split1K (a i₂)) := by
    have heq := add_eq_zero_iff_eq_polyK.mp hcv_zero
    calc c i₂ * (c i₁ * G₁ + split1K (a i₁))
        = c i₁ * c i₂ * G₁ + c i₂ * split1K (a i₁) := by ring
      _ = c i₁ * c i₂ * G₁ + c i₁ * split1K (a i₂) := by rw [heq]
      _ = c i₁ * (c i₂ * G₁ + split1K (a i₂)) := by ring
  refine ⟨?_, fun hne12 hdvd => ?_⟩
  · dsimp only
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    rw [etaLocalK_mul, etaLocalK_mul]
    have h1 := dLocalK_mul_of_dvd (P := P) (s := c i₂) hP1
    have h2 := dLocalK_mul_of_dvd (P := P) (s := c i₁) hP2
    have heqM : c i₂ * (Polynomial.C s_scal * (c i₁ * G₁ + split1K (a i₁))) =
        c i₁ * (Polynomial.C s_scal * (c i₂ * G₁ + split1K (a i₂))) := by
      calc _ = Polynomial.C s_scal * (c i₂ * (c i₁ * G₁ + split1K (a i₁))) := by ring
        _ = Polynomial.C s_scal * (c i₁ * (c i₂ * G₁ + split1K (a i₂))) := by rw [hM_rel]
        _ = _ := by ring
    have hdl : etaLocalK P (c i₂) * dLocalK P (Polynomial.C s_scal * (c i₁ * G₁ + split1K (a i₁))) =
        etaLocalK P (c i₁) * dLocalK P (Polynomial.C s_scal * (c i₂ * G₁ + split1K (a i₂))) := by
      rw [← h1, ← h2, heqM]
    calc _ = etaLocalK P (Polynomial.C s_scal) *
            (etaLocalK P (c i₂) * dLocalK P (Polynomial.C s_scal * (c i₁ * G₁ + split1K (a i₁)))) := by ring
      _ = etaLocalK P (Polynomial.C s_scal) *
            (etaLocalK P (c i₁) * dLocalK P (Polynomial.C s_scal * (c i₂ * G₁ + split1K (a i₂)))) := by rw [hdl]
      _ = _ := by ring
  · have hcu_ne : c i₂ * split0K (a i₁) + c i₁ * split0K (a i₂) ≠ 0 := fun h0 => by
      apply hndeg i₁ i₂ hne12
      have hsp1 := frobenius_split_exists_K (a i₁)
      have hsp2 := frobenius_split_exists_K (a i₂)
      have hsq : (c i₂) ^ 2 * a i₁ + (c i₁) ^ 2 * a i₂ =
          (c i₂ * split0K (a i₁) + c i₁ * split0K (a i₂)) ^ 2 +
          Polynomial.X * (c i₂ * split1K (a i₁) + c i₁ * split1K (a i₂)) ^ 2 := by
        rw [CharTwo.add_sq, CharTwo.add_sq]
        conv_lhs => rw [hsp1, hsp2]
        ring
      rw [hsq, h0, hcv_zero]; simp
    have halg : (Polynomial.C s_scal * c i₂) * (Polynomial.C s_scal * (c i₁ * G₀_base + split0K (a i₁))) +
        (Polynomial.C s_scal * c i₁) * (Polynomial.C s_scal * (c i₂ * G₀_base + split0K (a i₂))) =
        Polynomial.C (s_scal ^ 2) * (c i₂ * split0K (a i₁) + c i₁ * split0K (a i₂)) := by
      have h2p : (2 : K[X]) = 0 := two_eq_zero_polyK
      rw [map_pow]
      linear_combination (Polynomial.C s_scal ^ 2 * c i₁ * c i₂ * G₀_base) * h2p
    rw [halg] at hdvd
    have huC2 : IsUnit (Polynomial.C (s_scal ^ 2)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hs0))
    have hPcu : P ∣ c i₂ * split0K (a i₁) + c i₁ * split0K (a i₂) := (huC2.dvd_mul_left).mp hdvd
    have hd_base : c i₂ * split0K (a i₁) + c i₁ * split0K (a i₂) ∣ dilBaseBadModK c a := by
      unfold dilBaseBadModK
      refine dvd_mul_of_dvd_right (dvd_trans (dvd_monicizePolyK _) ?_) _
      exact Finset.dvd_prod_of_mem (a := (i₁, i₂)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hcu_ne⟩)
    exact hPnR (dvd_trans (dvd_trans hPcu hd_base) hBaseR)

/-- **Dilated Step 1 Odd Good-Row `O(1 / m^3)` Bound** over `K[X]`. -/
theorem dil_good_row_odd_avg_le_pow {L A E_A m k H_a j₁ K_gap hstar D₀ : ℕ}
    {c a : Fin L → K[X]} (hL : 1 ≤ L)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (hm48 : 48 ≤ m) (hmH : H_a + 1 ≤ m) (hkm : k ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L * (2 * k + hstar) + L * (k + D₀) ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * (k + j₁) ≤ m + k)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {G₁ : MonicDegK K m}
    (hgood : ¬ isBadDilRowOddK c a m j₁ K_gap hstar D₀ k G₁.1) :
    (|dilOddFibreSumK c a m G₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L) L (2 * L) / (m : ℝ) ^ A := by
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadDilRowOddK isBadDilBandsK at hgood; push Not at hgood
  have hsp_le : ∀ i, (split0K (a i)).natDegree ≤ H_a ∧ (split1K (a i)).natDegree ≤ H_a := fun i => by
    have h0 : (split0K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases h0 : split0K (a i) = 0; · simp [h0]
      · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
          have hc0 : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
            have := coeff_split0K (a i) (split0K (a i)).natDegree; intro hz; rw [hz, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr h0 this
          exact Polynomial.le_natDegree_of_ne_zero hc0
        omega
    have h1 : (split1K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases h1 : split1K (a i) = 0; · simp [h1]
      · have hle : 2 * (split1K (a i)).natDegree + 1 ≤ (a i).natDegree := by
          have hc1 : (a i).coeff (2 * (split1K (a i)).natDegree + 1) ≠ 0 := by
            have := coeff_split1K (a i) (split1K (a i)).natDegree; intro hz; rw [hz, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr h1 this
          exact Polynomial.le_natDegree_of_ne_zero hc1
        omega
    exact ⟨h0.trans (ha i), h1.trans (ha i)⟩
  let M : Fin L → K[X] := fun i => c i * G₁.1 + split1K (a i)
  have hM_props : ∀ i, (M i).Monic ∧ (M i).natDegree = (c i).natDegree + m := fun i => by
    have hcm := (hc i).1
    have hCGm : (c i * G₁.1).Monic := hcm.mul G₁.2.1
    have hCGd : (c i * G₁.1).natDegree = (c i).natDegree + m := by
      rw [Polynomial.natDegree_mul hcm.ne_zero G₁.2.1.ne_zero, G₁.2.2]
    have hlt : (split1K (a i)).natDegree < (c i * G₁.1).natDegree := by
      have := (hsp_le i).2; omega
    have hlt_deg : (split1K (a i)).degree < (c i * G₁.1).degree := by
      rw [Polynomial.degree_eq_natDegree hCGm.ne_zero]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
    exact ⟨hCGm.add_of_left hlt_deg, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hCGd]⟩
  set R := dilStep1BadModK c a 1 G₁.1 j₁
  have hBase := dilBaseBadModK_props hc ha
  have hRmon : R.Monic := by
    unfold R dilStep1BadModK
    exact (hBase.1.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ (fun _ _ =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)))
  have hRdeg : R.natDegree ≤ (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L * (2 * k + hstar) + L * (k + D₀) := by
    unfold R dilStep1BadModK
    simp only [map_one, one_mul]
    have h1 : (∏ i : Fin L, sqfullPartK (M i)).natDegree ≤ L * (2 * k + hstar) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _i : Fin L, (2 * k + hstar) := Finset.sum_le_sum (fun i _ => by
            have hfac := dil_eq_gcd_mul_copPart (hc i).1 (split1K (a i)) G₁.1
            have hgp := dilGcdK_props (hc i).1 (split1K (a i))
            have hcop0 : copPartPolyK (c i) (split1K (a i)) G₁.1 ≠ 0 := fun h0 =>
              (hM_props i).1.ne_zero (by change c i * G₁.1 + split1K (a i) = 0; rw [hfac, h0, mul_zero])
            have hsq := sqfullPartK_mul_natDegree_le hgp.1.ne_zero hcop0
            rw [← hfac] at hsq
            have hgd := (hgood i).1; have := hgp.2.2.2.1; have := (hc i).2
            change (sqfullPartK (c i * G₁.1 + split1K (a i))).natDegree ≤ 2 * k + hstar; omega)
        _ = L * (2 * k + hstar) := by simp
    have h2 : (∏ i : Fin L, j0SmoothSqfK j₁ (M i)).natDegree ≤ L * (k + D₀) := by
      have hmon_sm : ∀ i : Fin L, (j0SmoothSqfK j₁ (M i)).Monic := fun i =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmon_sm i)]
      calc _ ≤ ∑ _i : Fin L, (k + D₀) := Finset.sum_le_sum (fun i _ => by
            have hfac := dil_eq_gcd_mul_copPart (hc i).1 (split1K (a i)) G₁.1
            have hgp := dilGcdK_props (hc i).1 (split1K (a i))
            have hcop0 : copPartPolyK (c i) (split1K (a i)) G₁.1 ≠ 0 := fun h0 =>
              (hM_props i).1.ne_zero (by change c i * G₁.1 + split1K (a i) = 0; rw [hfac, h0, mul_zero])
            have hsm := j0SmoothSqfK_mul_natDegree_le (j₀ := j₁) hgp.1.ne_zero hcop0
            rw [← hfac] at hsm
            have hgd := (hgood i).2.1; have := hgp.2.2.2.1; have := (hc i).2
            change (j0SmoothSqfK j₁ (c i * G₁.1 + split1K (a i))).natDegree ≤ k + D₀; omega)
        _ = L * (k + D₀) := by simp
    have hm1 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a * ∏ i : Fin L, sqfullPartK (M i))
      (q := ∏ i : Fin L, j0SmoothSqfK j₁ (M i))
    have hm2 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a) (q := ∏ i : Fin L, sqfullPartK (M i))
    have := hBase.2.1
    change (dilBaseBadModK c a * (∏ i : Fin L, sqfullPartK (M i)) * (∏ i : Fin L, j0SmoothSqfK j₁ (M i))).natDegree ≤ _
    omega
  have hBaseR : dilBaseBadModK c a ∣ R := by
    unfold R dilStep1BadModK; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hsqfR : ∀ i, sqfullPartK (M i) ∣ R := fun i => by
    unfold R dilStep1BadModK; simp only [map_one, one_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
  have hsmallR : ∀ i : Fin L, ∀ P ∈ irredSuppK (sqfreePartK (M i)), P.natDegree ≤ j₁ → P ∣ R := fun i P hP hPle => by
    unfold R dilStep1BadModK; simp only [map_one, one_mul]
    refine dvd_mul_of_dvd_right (dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) _
    unfold j0SmoothSqfK; exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hP, hPle⟩)
  set S_lp := (Finset.univ.biUnion (fun i : Fin L => irredSuppK (sqfreePartK (M i)))).filter
    (fun P => j₁ < P.natDegree ∧ ¬ (P ∣ R))
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact monic_of_mem_irredSuppK hPm
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact prime_of_mem_irredSuppK hPm
  have hP_in_cop : ∀ (i : Fin L) {P : K[X]}, P ∈ irredSuppK (sqfreePartK (M i)) → ¬ (P ∣ R) →
      P ∈ irredSuppK (copPartPolyK (c i) (split1K (a i)) G₁.1) := fun i P hP hPnR => by
    have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
    have hfac := dil_eq_gcd_mul_copPart (hc i).1 (split1K (a i)) G₁.1
    have hgp := dilGcdK_props (hc i).1 (split1K (a i))
    have hcop0 : copPartPolyK (c i) (split1K (a i)) G₁.1 ≠ 0 := fun h0 =>
      (hM_props i).1.ne_zero (by change c i * G₁.1 + split1K (a i) = 0; rw [hfac, h0, mul_zero])
    have hPdM : P ∣ M i := ((mem_irredSuppK_iff (hM_props i).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
    change P ∣ c i * G₁.1 + split1K (a i) at hPdM; rw [hfac] at hPdM
    have hPnd_g : ¬ (P ∣ dilGcdK (c i) (split1K (a i))) := fun hdg =>
      hPnR (dvd_trans (dvd_trans (dvd_trans hdg hgp.2.1) (hBase.2.2.2.1 i)) hBaseR)
    exact (mem_irredSuppK_iff hcop0).mpr ⟨hPm, hPpr.irreducible, (hPpr.dvd_or_dvd hPdM).resolve_left hPnd_g⟩
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m + k := fun P hP => by
    obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hPd := ((mem_irredSuppK_iff (hM_props i).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hPm).1).2.2
    have hle := Polynomial.natDegree_le_of_dvd hPd (hM_props i).1.ne_zero
    rw [(hM_props i).2] at hle; have := (hc i).2; omega
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m + 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m + k) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hPnR := (Finset.mem_filter.mp hP).2.2
    have := (hgood i).2.2.1 P (hP_in_cop i hPm hPnR) h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m + 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m + 2) / 2) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hPnR := (Finset.mem_filter.mp hP).2.2
    have := (hgood i).2.2.2 P (hP_in_cop i hPm hPnR) h1; omega
  have hS_sum_ge : ((m + 1) + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    let i0 : Fin L := ⟨0, by omega⟩
    have h1 := largePrimes_sum_ge_of_one_conductor (M₀ := M i0) (R := R) (S_lp := S_lp)
      (hM_props i0).1 hRmon (hsqfR i0) (fun P hP => by
        by_cases hPR : P ∣ R
        · exact Or.inl hPR
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, hP⟩, ?_, hPR⟩)
          by_contra hle; push Not at hle; exact hPR (hsmallR i0 P hP hle))
    rw [(hM_props i0).2] at h1; omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m + k)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  let sys : DilatedSubBoxSystemK K :=
    { J := L
      hJ := hL
      α := α
      β := β
      hbal := hbal
      j₀ := j₁
      M := M
      s := c
      b := fun i => split0K (a i)
      ε := fun i => oddInfSignK K (M i).natDegree
      hMm := fun i => (hM_props i).1
      hε := fun i => by unfold oddInfSignK; exact abs_signZ2_31 _
      hsingle := fun x hx i => by
        have hfn : frobNormMapK x ∈ Polynomial.degreeLT K (m + 1) := by
          rw [← hαβ]; exact (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx
        have hAdeg : (c i * frobNormMapK x + split0K (a i)).natDegree ≤ (M i).natDegree := by
          rw [(hM_props i).2]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := (hsp_le i).1; omega))
          by_cases hx0 : frobNormMapK x = 0
          · rw [hx0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
          · have hlt := natDegree_lt_of_mem_degreeLTK hfn hx0
            exact Polynomial.natDegree_mul_le.trans (by omega)
        have h1 := single_crt_split_of_sign_K (M := M i) (u := 0) (hM_props i).1
          (splitPairK (c i * frobNormMapK x + split0K (a i))) (oddInfSignK K (M i).natDegree)
          (fun W hcop hW => by
            rw [frobNormMapK_splitPairK, add_zero] at hcop hW ⊢
            exact muK_frob_single_odd (by rw [(hM_props i).2]; omega) hAdeg (hM_props i).1 rfl hcop hW)
        simpa only [frobNormMapK_splitPairK, add_zero, chiDilMulPK] using h1
      R := R
      hRm := hRmon
      hRdeg := by omega
      hsqfR := hsqfR
      hPR_s := fun i P _ _ hPnR hPc => hPnR (dvd_trans (dvd_trans hPc (hBase.2.2.2.1 i)) hBaseR)
      hcompat := fun P hIrr hPm hPnR i₁ i₂ h1 h2 => by
        have hP1 : P ∣ Polynomial.C (1 : K) * (c i₁ * G₁.1 + split1K (a i₁)) := by
          rw [map_one, one_mul]
          exact ((mem_irredSuppK_iff (hM_props i₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
        have hP2 : P ∣ Polynomial.C (1 : K) * (c i₂ * G₁.1 + split1K (a i₂)) := by
          rw [map_one, one_mul]
          exact ((mem_irredSuppK_iff (hM_props i₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2
        have := (dil_step1_compat_and_sep (fun i => (hc i).1) hndeg one_ne_zero G₁.1 0 hBaseR hPm hIrr hPnR hP1 hP2).1
        simpa only [map_one, one_mul] using this
      hsep := fun P hPm hIrr hPnR i₁ i₂ hne h1 h2 => by
        have hP1 : P ∣ Polynomial.C (1 : K) * (c i₁ * G₁.1 + split1K (a i₁)) := by
          rw [map_one, one_mul]
          exact ((mem_irredSuppK_iff (hM_props i₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
        have hP2 : P ∣ Polynomial.C (1 : K) * (c i₂ * G₁.1 + split1K (a i₂)) := by
          rw [map_one, one_mul]
          exact ((mem_irredSuppK_iff (hM_props i₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2
        have := (dil_step1_compat_and_sep (fun i => (hc i).1) hndeg one_ne_zero G₁.1 0 hBaseR hPm hIrr hPnR hP1 hP2).2 hne
        simpa only [map_one, one_mul, mul_zero, zero_add] using this
      T := T
      hTsub := hTsub
      hTge := by rwa [hαβ]
      hTlt := by rwa [hαβ]
      hT1 := hT1
      hrest_cap := by rwa [hαβ] }
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * (m + k) := by
    have h1 : (∑ P ∈ S_lp, P.natDegree) ≤ ∑ i : Fin L, ∑ P ∈ irredSuppK (sqfreePartK (M i)), P.natDegree := by
      have hsub : S_lp ⊆ Finset.univ.biUnion (fun i : Fin L => irredSuppK (sqfreePartK (M i))) := Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      have aux : ∀ s : Finset (Fin L), (∑ P ∈ s.biUnion (fun i => irredSuppK (sqfreePartK (M i))), P.natDegree) ≤
          ∑ i ∈ s, ∑ P ∈ irredSuppK (sqfreePartK (M i)), P.natDegree := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hx]
          exact ((Nat.le_add_right _ _).trans_eq Finset.sum_union_inter).trans (Nat.add_le_add_left ih _)
      exact aux Finset.univ
    refine h1.trans ?_
    calc _ ≤ ∑ i : Fin L, (M i).natDegree := Finset.sum_le_sum (fun i _ => by
          have hdvd : (∏ P ∈ irredSuppK (sqfreePartK (M i)), P) ∣ M i := by
            have h1' : (∏ P ∈ irredSuppK (sqfreePartK (M i)), P) = sqfreePartK (M i) := by
              have hU_eq : irredSuppK (sqfreePartK (M i)) = (irredSuppK (M i)).filter (fun P => multK (M i) P = 1) := by
                ext P; simp only [Finset.mem_filter]; exact mem_irredSuppK_sqfreePartK
              rw [hU_eq]; rfl
            rw [h1']; exact ⟨sqfullPartK (M i), monic_eq_sqfreePartK_mul_sqfullPartK (hM_props i).1⟩
          have hle := Polynomial.natDegree_le_of_dvd hdvd (hM_props i).1.ne_zero
          rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hle)
      _ ≤ ∑ _i : Fin L, (m + k) := Finset.sum_le_sum (fun i _ => by rw [(hM_props i).2]; have := (hc i).2; omega)
      _ = L * (m + k) := by simp
  have hS_sum_le_2Lm : (∑ P ∈ S_lp, P.natDegree) ≤ (2 * L) * m := by
    refine hS_sum_le.trans ?_; nlinarith
  have ht_le : sys.Bs.length ≤ 2 * L := by
    change (greedyBinPackK (α + β - j₁) (S_lp \ T).toList).length ≤ 2 * L
    rw [hαβ]
    exact card_greedyBinPackK_le_two_mul_M (m := m + k) (mBox := m + 1) (j₀ := j₁) (M_cnt := L)
      hL hTsub (by omega) hS_mon hS_sum_le hTge (by
        have hsub : (m + k) - (m + 1) + j₁ ≤ k + j₁ := by omega
        exact (Nat.mul_le_mul_left (2 * L + 1) hsub).trans hpack_fit)
  have hsumB : (∑ r : Fin sys.Bs.length, (irredSuppK (sys.Bs[r.1])).card) ≤ (2 * L) * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le_2Lm
  have hQirred : irredSuppK sys.Qstar = T := by
    have : sys.Qstar = ∏ P ∈ T, P := rfl
    rw [this]; exact prod_monic_primes_irredSuppK_eq_31b T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : sys.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK sys.Qstar).card ≤ (2 * L) * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ (2 * L) * m := hS_sum_le_2Lm
  have hRterm : (qK K : ℝ) ^ (-((α + β - 2 * R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
  have hbr :
      ((irredSuppK sys.Qstar).card ≤ 2 ∧ K_gap ≤ (α + β) - sys.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ α + β ∧ (α + β) / 6 - 1 ≤ (α + β) - sys.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((α + β) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg, hαβ]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg, hαβ]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, by rwa [hαβ]⟩
  have hsum_eq : (dilOddFibreSumK c a m G₁.1 : ℝ) =
      ∑ x ∈ subBoxK α β 0,
        ((∏ j : Fin L, muK ((c j * frobNormMapK x + split0K (a j)) ^ 2 + Polynomial.X * (M j) ^ 2) : ℤ) : ℝ) := by
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    unfold dilOddFibreSumK; rw [Int.cast_sum]
    symm
    refine Finset.sum_bij (fun x hx => ⟨frobNormMapK x, by rwa [← hαβ, ← mem_subBoxK_zero_iff_frobNormMapK_mem hbal]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => frobNormMapK_injective (congrArg Subtype.val heq))
      (fun G₀ _ => ⟨splitPairK G₀.1, (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr
        (by rw [frobNormMapK_splitPairK, hαβ]; exact G₀.2), Subtype.ext (frobNormMapK_splitPairK G₀.1)⟩)
      (fun _ _ => rfl)
  rw [hsum_eq, ← hαβ]
  exact dilated_subbox_avg_le_pow (t_max := 2 * L) (M_cnt := 2 * L) (A := A) (E_A := E_A)
    (m := m) (K_gap := K_gap) sys hsmallR (by omega) (by omega) ht_le
    (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
    hsumB hωm hqj1 hRterm hbr

/-- **Dilated Step 1 Even Good-Row `O(1 / m^3)` Bound** over `K[X]`. -/
theorem dil_good_row_even_avg_le_pow {L A E_A m κ₀ k H_a j₁ K_gap hstar D₀ : ℕ}
    {c a : Fin L → K[X]} (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (hm_box48 : 48 + 2 * κ₀ ≤ m) (hmH : 2 * κ₀ + 2 + H_a ≤ m) (hkm : k ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L * (2 * k + hstar) + L * (k + D₀) ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (k + 2 * κ₀ + j₁) ≤ m + k)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {G₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadDilRowEvenK c a m κ₀ j₁ K_gap hstar D₀ k G₁.1) :
    (|dilEvenFibreSumK c a m G₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L) L (2 * L) / (m : ℝ) ^ A := by
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadDilRowEvenK isBadDilBandsK at hgood; push Not at hgood
  obtain ⟨hG1_ne, hG1_deg, hgood_i⟩ := hgood
  have hG1_lt : G₁.1.natDegree < m := natDegree_lt_of_mem_degreeLTK G₁.2 hG1_ne
  set c₀ : K := G₁.1.leadingCoeff
  have hc₀ : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG1_ne
  set Kcod := m - G₁.1.natDegree
  have hKcod1 : 1 ≤ Kcod := by omega
  have hKcod_le : Kcod ≤ κ₀ := by omega
  set mBox := m - (2 * Kcod - 1)
  have hmBox_ge : m - 2 * κ₀ ≤ mBox := by dsimp only [mBox]; omega
  have hmBox_le : mBox ≤ m := by dsimp only [mBox]; omega
  have hsp_le : ∀ i, (split0K (a i)).natDegree ≤ H_a ∧ (split1K (a i)).natDegree ≤ H_a := fun i => by
    have h0 : (split0K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases h0 : split0K (a i) = 0; · simp [h0]
      · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
          have hc0' : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
            have := coeff_split0K (a i) (split0K (a i)).natDegree; intro hz; rw [hz, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr h0 this
          exact Polynomial.le_natDegree_of_ne_zero hc0'
        omega
    have h1 : (split1K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases h1 : split1K (a i) = 0; · simp [h1]
      · have hle : 2 * (split1K (a i)).natDegree + 1 ≤ (a i).natDegree := by
          have hc1' : (a i).coeff (2 * (split1K (a i)).natDegree + 1) ≠ 0 := by
            have := coeff_split1K (a i) (split1K (a i)).natDegree; intro hz; rw [hz, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr h1 this
          exact Polynomial.le_natDegree_of_ne_zero hc1'
        omega
    exact ⟨h0.trans (ha i), h1.trans (ha i)⟩
  let F1i : Fin L → K[X] := fun i => c i * G₁.1 + split1K (a i)
  let M : Fin L → K[X] := fun i => Polynomial.C c₀⁻¹ * F1i i
  have hF1i_props : ∀ i, (F1i i).leadingCoeff = c₀ ∧ (F1i i).natDegree = (c i).natDegree + (m - Kcod) := fun i => by
    have hCG0 : c i * G₁.1 ≠ 0 := mul_ne_zero (hc i).1.ne_zero hG1_ne
    have hCGd : (c i * G₁.1).natDegree = (c i).natDegree + (m - Kcod) := by
      rw [Polynomial.natDegree_mul (hc i).1.ne_zero hG1_ne]; omega
    have hCGlc : (c i * G₁.1).leadingCoeff = c₀ := by
      rw [Polynomial.leadingCoeff_mul, (hc i).1.leadingCoeff, one_mul]
    have hlt : (split1K (a i)).natDegree < (c i * G₁.1).natDegree := by
      have := (hsp_le i).2; omega
    have hpair := add_leadingCoeff_and_natDegree_eq hlt
    exact ⟨hpair.1.trans hCGlc, hpair.2.trans hCGd⟩
  have hM_props : ∀ i, (M i).Monic ∧ (M i).natDegree = (c i).natDegree + (m - Kcod) ∧ F1i i = Polynomial.C c₀ * M i := fun i => by
    have hmon := monic_C_inv_mul_of_leadingCoeff hc₀ (hF1i_props i).1
    have hdeg : (M i).natDegree = (c i).natDegree + (m - Kcod) := by
      unfold M; rw [Polynomial.natDegree_C_mul (inv_ne_zero hc₀), (hF1i_props i).2]
    have hfac : F1i i = Polynomial.C c₀ * M i := by
      unfold M; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
    exact ⟨hmon, hdeg, hfac⟩
  set R := dilStep1BadModK c a c₀⁻¹ G₁.1 j₁
  have hBase := dilBaseBadModK_props hc ha
  have hRmon : R.Monic := by
    unfold R dilStep1BadModK
    exact (hBase.1.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ (fun _ _ =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)))
  have hRdeg : R.natDegree ≤ (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L * (2 * k + hstar) + L * (k + D₀) := by
    unfold R dilStep1BadModK
    have h1 : (∏ i : Fin L, sqfullPartK (M i)).natDegree ≤ L * (2 * k + hstar) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _i : Fin L, (2 * k + hstar) := Finset.sum_le_sum (fun i _ => by
            dsimp only [M]; rw [sqfullPartK_C_mul (inv_ne_zero hc₀)]
            have hfac := dil_eq_gcd_mul_copPart (hc i).1 (split1K (a i)) G₁.1
            have hgp := dilGcdK_props (hc i).1 (split1K (a i))
            have hF10 : F1i i ≠ 0 := fun h0 => hc₀ (by rw [← (hF1i_props i).1, h0, Polynomial.leadingCoeff_zero])
            have hcop0 : copPartPolyK (c i) (split1K (a i)) G₁.1 ≠ 0 := fun h0 => hF10 (by dsimp only [F1i]; rw [hfac, h0, mul_zero])
            have hsq := sqfullPartK_mul_natDegree_le hgp.1.ne_zero hcop0
            rw [← hfac] at hsq
            have hgd := (hgood_i i).1; have := hgp.2.2.2.1; have := (hc i).2
            change (sqfullPartK (c i * G₁.1 + split1K (a i))).natDegree ≤ 2 * k + hstar; omega)
        _ = L * (2 * k + hstar) := by simp
    have h2 : (∏ i : Fin L, j0SmoothSqfK j₁ (M i)).natDegree ≤ L * (k + D₀) := by
      have hmon_sm : ∀ i : Fin L, (j0SmoothSqfK j₁ (M i)).Monic := fun i =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmon_sm i)]
      calc _ ≤ ∑ _i : Fin L, (k + D₀) := Finset.sum_le_sum (fun i _ => by
            dsimp only [M]; rw [j0SmoothSqfK_C_mul (inv_ne_zero hc₀)]
            have hfac := dil_eq_gcd_mul_copPart (hc i).1 (split1K (a i)) G₁.1
            have hgp := dilGcdK_props (hc i).1 (split1K (a i))
            have hF10 : F1i i ≠ 0 := fun h0 => hc₀ (by rw [← (hF1i_props i).1, h0, Polynomial.leadingCoeff_zero])
            have hcop0 : copPartPolyK (c i) (split1K (a i)) G₁.1 ≠ 0 := fun h0 => hF10 (by dsimp only [F1i]; rw [hfac, h0, mul_zero])
            have hsm := j0SmoothSqfK_mul_natDegree_le (j₀ := j₁) hgp.1.ne_zero hcop0
            rw [← hfac] at hsm
            have hgd := (hgood_i i).2.1; have := hgp.2.2.2.1; have := (hc i).2
            change (j0SmoothSqfK j₁ (c i * G₁.1 + split1K (a i))).natDegree ≤ k + D₀; omega)
        _ = L * (k + D₀) := by simp
    have hm1 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a * ∏ i : Fin L, sqfullPartK (M i))
      (q := ∏ i : Fin L, j0SmoothSqfK j₁ (M i))
    have hm2 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a) (q := ∏ i : Fin L, sqfullPartK (M i))
    have := hBase.2.1
    change (dilBaseBadModK c a * (∏ i : Fin L, sqfullPartK (M i)) * (∏ i : Fin L, j0SmoothSqfK j₁ (M i))).natDegree ≤ _
    omega
  have hBaseR : dilBaseBadModK c a ∣ R := by
    unfold R dilStep1BadModK; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hsqfR : ∀ i, sqfullPartK (M i) ∣ R := fun i => by
    unfold R dilStep1BadModK
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
  have hsmallR : ∀ i : Fin L, ∀ P ∈ irredSuppK (sqfreePartK (M i)), P.natDegree ≤ j₁ → P ∣ R := fun i P hP hPle => by
    unfold R dilStep1BadModK
    refine dvd_mul_of_dvd_right (dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) _
    unfold j0SmoothSqfK; exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hP, hPle⟩)
  set S_lp := (Finset.univ.biUnion (fun i : Fin L => irredSuppK (sqfreePartK (M i)))).filter
    (fun P => j₁ < P.natDegree ∧ ¬ (P ∣ R))
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact monic_of_mem_irredSuppK hPm
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact prime_of_mem_irredSuppK hPm
  have hP_in_cop : ∀ (i : Fin L) {P : K[X]}, P ∈ irredSuppK (sqfreePartK (M i)) → ¬ (P ∣ R) →
      P ∈ irredSuppK (copPartPolyK (c i) (split1K (a i)) G₁.1) := fun i P hP hPnR => by
    have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
    have hfac := dil_eq_gcd_mul_copPart (hc i).1 (split1K (a i)) G₁.1
    have hgp := dilGcdK_props (hc i).1 (split1K (a i))
    have hF10 : F1i i ≠ 0 := fun h0 => hc₀ (by rw [← (hF1i_props i).1, h0, Polynomial.leadingCoeff_zero])
    have hcop0 : copPartPolyK (c i) (split1K (a i)) G₁.1 ≠ 0 := fun h0 => hF10 (by dsimp only [F1i]; rw [hfac, h0, mul_zero])
    have hPdM : P ∣ F1i i := by
      have h1 := ((mem_irredSuppK_iff (hM_props i).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc₀))).dvd_mul_left.mp h1
    change P ∣ c i * G₁.1 + split1K (a i) at hPdM; rw [hfac] at hPdM
    have hPnd_g : ¬ (P ∣ dilGcdK (c i) (split1K (a i))) := fun hdg =>
      hPnR (dvd_trans (dvd_trans (dvd_trans hdg hgp.2.1) (hBase.2.2.2.1 i)) hBaseR)
    exact (mem_irredSuppK_iff hcop0).mpr ⟨hPm, hPpr.irreducible, (hPpr.dvd_or_dvd hPdM).resolve_left hPnd_g⟩
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m + k := fun P hP => by
    obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hPd := ((mem_irredSuppK_iff (hM_props i).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hPm).1).2.2
    have hle := Polynomial.natDegree_le_of_dvd hPd (hM_props i).1.ne_zero
    rw [(hM_props i).2.1] at hle; have := (hc i).2; omega
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m + k) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have := (hgood_i i).2.2.1 P (hP_in_cop i hPm (Finset.mem_filter.mp hP).2.2) (by omega); omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨i, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have := (hgood_i i).2.2.2 P (hP_in_cop i hPm (Finset.mem_filter.mp hP).2.2) (by omega); omega
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    let i0 : Fin L := ⟨0, by omega⟩
    have h1 := largePrimes_sum_ge_of_one_conductor (M₀ := M i0) (R := R) (S_lp := S_lp)
      (hM_props i0).1 hRmon (hsqfR i0) (fun P hP => by
        by_cases hPR : P ∣ R
        · exact Or.inl hPR
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0, hP⟩, ?_, hPR⟩)
          by_contra hle; push Not at hle; exact hPR (hsmallR i0 P hP hle))
    rw [(hM_props i0).2.1] at h1; omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m + k)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by omega) hS_deg_le hS_no_top
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * (m + k) := by
    have hsub : S_lp ⊆ Finset.univ.biUnion (fun i : Fin L => irredSuppK (sqfreePartK (M i))) := Finset.filter_subset _ _
    have h1 : (∑ P ∈ S_lp, P.natDegree) ≤ ∑ i : Fin L, ∑ P ∈ irredSuppK (sqfreePartK (M i)), P.natDegree := by
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      have aux : ∀ s : Finset (Fin L), (∑ P ∈ s.biUnion (fun i => irredSuppK (sqfreePartK (M i))), P.natDegree) ≤
          ∑ i ∈ s, ∑ P ∈ irredSuppK (sqfreePartK (M i)), P.natDegree := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hx]
          exact ((Nat.le_add_right _ _).trans_eq Finset.sum_union_inter).trans (Nat.add_le_add_left ih _)
      exact aux Finset.univ
    refine h1.trans ?_
    calc _ ≤ ∑ i : Fin L, (M i).natDegree := Finset.sum_le_sum (fun i _ => by
          have hdvd : (∏ P ∈ irredSuppK (sqfreePartK (M i)), P) ∣ M i := by
            have h1' : (∏ P ∈ irredSuppK (sqfreePartK (M i)), P) = sqfreePartK (M i) := by
              have hU_eq : irredSuppK (sqfreePartK (M i)) = (irredSuppK (M i)).filter (fun P => multK (M i) P = 1) := by
                ext P; simp only [Finset.mem_filter]; exact mem_irredSuppK_sqfreePartK
              rw [hU_eq]; rfl
            rw [h1']; exact ⟨sqfullPartK (M i), monic_eq_sqfreePartK_mul_sqfullPartK (hM_props i).1⟩
          have hle := Polynomial.natDegree_le_of_dvd hdvd (hM_props i).1.ne_zero
          rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hle)
      _ ≤ ∑ _i : Fin L, (m + k) := Finset.sum_le_sum (fun i _ => by rw [(hM_props i).2.1]; have := (hc i).2; omega)
      _ = L * (m + k) := by simp
  have hS_sum_le_2Lm : (∑ P ∈ S_lp, P.natDegree) ≤ (2 * L) * m := by refine hS_sum_le.trans ?_; nlinarith
  set α := (mBox + 1) / 2; set β := mBox / 2
  have hαβ : α + β = mBox := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  unfold dilEvenFibreSumK
  rw [Int.cast_sum]
  refine abs_sum_monicDegK_le_subBox_avg_31c hmBox_le
    (fun G₀ => ∏ i : Fin L, muK ((c i * G₀ + split0K (a i)) ^ 2 + Polynomial.X * (F1i i) ^ 2))
    (vdcPowConst (2 * L) L (2 * L) / (m : ℝ) ^ A) (fun G₀_base => ?_)
  let sys : DilatedSubBoxSystemK K :=
    { J := L
      hJ := hL
      α := α
      β := β
      hbal := hbal
      j₀ := j₁
      M := M
      s := fun i => Polynomial.C c₀⁻¹ * c i
      b := fun i => Polynomial.C c₀⁻¹ * (c i * G₀_base.1 + split0K (a i))
      ε := fun i => evenInfSignK (c i * G₀_base.1 + split0K (a i)) (F1i i)
      hMm := fun i => (hM_props i).1
      hε := fun i => by unfold evenInfSignK; exact abs_signZ2_31 _
      hsingle := fun x hx i => by
        have hfn : frobNormMapK x ∈ Polynomial.degreeLT K mBox := by
          rw [← hαβ]; exact (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx
        set Fb := c i * G₀_base.1 + split0K (a i)
        set δ := c i * frobNormMapK x
        have hFb_m : Fb.Monic := by
          have hCGm : (c i * G₀_base.1).Monic := (hc i).1.mul G₀_base.2.1
          have hCGd : (c i * G₀_base.1).natDegree = (c i).natDegree + m := by
            rw [Polynomial.natDegree_mul (hc i).1.ne_zero G₀_base.2.1.ne_zero, G₀_base.2.2]
          have hlt : (split0K (a i)).natDegree < (c i * G₀_base.1).natDegree := by
            have := (hsp_le i).1; omega
          exact hCGm.add_of_left (by rw [Polynomial.degree_eq_natDegree hCGm.ne_zero]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt))
        have hFb_d : Fb.natDegree = (c i).natDegree + m := by
          have hCGd : (c i * G₀_base.1).natDegree = (c i).natDegree + m := by
            rw [Polynomial.natDegree_mul (hc i).1.ne_zero G₀_base.2.1.ne_zero, G₀_base.2.2]
          have hlt : (split0K (a i)).natDegree < (c i * G₀_base.1).natDegree := by
            have := (hsp_le i).1; omega
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hCGd]
        have hδ_deg : Fb.natDegree + δ.natDegree ≤ 2 * (M i).natDegree := by
          rw [hFb_d, (hM_props i).2.1]
          by_cases hx0 : frobNormMapK x = 0
          · dsimp only [δ]; rw [hx0, mul_zero, Polynomial.natDegree_zero]; omega
          · have hlt := natDegree_lt_of_mem_degreeLTK hfn hx0
            have hdle : δ.natDegree ≤ (c i).natDegree + (mBox - 1) :=
              Polynomial.natDegree_mul_le.trans (by omega)
            dsimp only [mBox] at hdle; omega
        have harg : (Polynomial.C c₀⁻¹ * c i * frobNormMapK x + Polynomial.C c₀⁻¹ * Fb) =
            Polynomial.C c₀⁻¹ * (Fb + δ) := by dsimp only [δ]; ring
        have h1 := single_crt_split_of_sign_K (M := M i) (u := 0) (hM_props i).1
          (splitPairK (Polynomial.C c₀⁻¹ * (Fb + δ))) (evenInfSignK Fb (F1i i))
          (fun W hcop hW => by
            rw [frobNormMapK_splitPairK, add_zero] at hcop hW ⊢
            have hcop' : IsCoprime (Fb + δ) (M i) := by
              obtain ⟨p, q, hpq⟩ := hcop
              exact ⟨p * Polynomial.C c₀⁻¹, q, by linear_combination hpq⟩
            have hmu_eq : muK ((Polynomial.C c₀⁻¹ * (Fb + δ)) ^ 2 + Polynomial.X * (M i) ^ 2) =
                muK ((Fb + δ) ^ 2 + Polynomial.X * (F1i i) ^ 2) := by
              rw [(hM_props i).2.2]
              have halg : (Fb + δ) ^ 2 + Polynomial.X * (Polynomial.C c₀ * M i) ^ 2 =
                  Polynomial.C (c₀ ^ 2) * ((Polynomial.C c₀⁻¹ * (Fb + δ)) ^ 2 + Polynomial.X * (M i) ^ 2) := by
                have hC : Polynomial.C c₀ * Polynomial.C c₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc₀, map_one]
                have hC2 : Polynomial.C c₀ ^ 2 * (Polynomial.C c₀⁻¹) ^ 2 = 1 := by rw [← mul_pow, hC, one_pow]
                rw [map_pow]; linear_combination -((Fb + δ) ^ 2) * hC2
              rw [halg, muK_C_mul (pow_ne_zero 2 hc₀)]
            rw [hmu_eq]
            exact muK_frob_single_even hFb_m hFb_d hc₀ (hM_props i).1 rfl (hM_props i).2.2
              (by rw [(hM_props i).2.1]; omega) (hFb_d ▸ hδ_deg) hcop' hW)
        simpa only [frobNormMapK_splitPairK, add_zero, chiDilMulPK, harg] using h1
      R := R
      hRm := hRmon
      hRdeg := by omega
      hsqfR := hsqfR
      hPR_s := fun i P _ _ hPnR hPs => by
        have hPc : P ∣ c i := (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc₀))).dvd_mul_left.mp hPs
        exact hPnR (dvd_trans (dvd_trans hPc (hBase.2.2.2.1 i)) hBaseR)
      hcompat := fun P hIrr hPm hPnR i₁ i₂ h1 h2 =>
        (dil_step1_compat_and_sep (fun i => (hc i).1) hndeg (inv_ne_zero hc₀) G₁.1 G₀_base.1 hBaseR hPm hIrr hPnR
          ((mem_irredSuppK_iff (hM_props i₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
          ((mem_irredSuppK_iff (hM_props i₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2).1
      hsep := fun P hPm hIrr hPnR i₁ i₂ hne h1 h2 =>
        (dil_step1_compat_and_sep (fun i => (hc i).1) hndeg (inv_ne_zero hc₀) G₁.1 G₀_base.1 hBaseR hPm hIrr hPnR
          ((mem_irredSuppK_iff (hM_props i₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
          ((mem_irredSuppK_iff (hM_props i₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2).2 hne
      T := T
      hTsub := hTsub
      hTge := by rwa [hαβ]
      hTlt := by rwa [hαβ]
      hT1 := hT1
      hrest_cap := by rwa [hαβ] }
  have ht_le : sys.Bs.length ≤ 2 * L := by
    change (greedyBinPackK (α + β - j₁) (S_lp \ T).toList).length ≤ 2 * L
    rw [hαβ]
    exact card_greedyBinPackK_le_two_mul_M (m := m + k) (mBox := mBox) (j₀ := j₁) (M_cnt := L)
      hL hTsub (by omega) hS_mon hS_sum_le hTge (by
        have hsub : (m + k) - mBox + j₁ ≤ k + 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
        exact (Nat.mul_le_mul_left (2 * L + 1) hsub).trans hpack_fit)
  have hsumB : (∑ r : Fin sys.Bs.length, (irredSuppK (sys.Bs[r.1])).card) ≤ (2 * L) * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le_2Lm
  have hQirred : irredSuppK sys.Qstar = T := by
    have : sys.Qstar = ∏ P ∈ T, P := rfl
    rw [this]; exact prod_monic_primes_irredSuppK_eq_31b T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : sys.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK sys.Qstar).card ≤ (2 * L) * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ (2 * L) * m := hS_sum_le_2Lm
  have hRterm : (qK K : ℝ) ^ (-((α + β - 2 * R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
  have hqmb16' : (qK K : ℝ) ^ (-(((α + β) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by rw [hαβ]; exact Nat.div_le_div_right hmBox_ge))
  have hbr :
      ((irredSuppK sys.Qstar).card ≤ 2 ∧ K_gap ≤ (α + β) - sys.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ α + β ∧ (α + β) / 6 - 1 ≤ (α + β) - sys.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((α + β) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg, hαβ]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg, hαβ]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16'⟩
  have hsum_eq : (∑ x ∈ subBoxK α β 0,
      ((∏ i : Fin L, muK ((c i * (G₀_base.1 + frobNormMapK x) + split0K (a i)) ^ 2 + Polynomial.X * (F1i i) ^ 2) : ℤ) : ℝ)) =
      ∑ x ∈ subBoxK α β 0,
        ((∏ i : Fin L, muK ((sys.s i * frobNormMapK x + sys.b i) ^ 2 + Polynomial.X * (M i) ^ 2) : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl (fun x _ => congrArg (fun z : ℤ => (z : ℝ)) (Finset.prod_congr rfl (fun i _ => ?_)))
    dsimp only [sys]
    have halg : (c i * (G₀_base.1 + frobNormMapK x) + split0K (a i)) ^ 2 + Polynomial.X * (F1i i) ^ 2 =
        Polynomial.C (c₀ ^ 2) *
          ((Polynomial.C c₀⁻¹ * c i * frobNormMapK x + Polynomial.C c₀⁻¹ * (c i * G₀_base.1 + split0K (a i))) ^ 2 +
            Polynomial.X * (M i) ^ 2) := by
      rw [(hM_props i).2.2, map_pow]
      have hC : Polynomial.C c₀ * Polynomial.C c₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc₀, map_one]
      have hC2 : Polynomial.C c₀ ^ 2 * (Polynomial.C c₀⁻¹) ^ 2 = 1 := by rw [← mul_pow, hC, one_pow]
      linear_combination -((c i * (G₀_base.1 + frobNormMapK x) + split0K (a i)) ^ 2) * hC2
    rw [halg, muK_C_mul (pow_ne_zero 2 hc₀)]
  have hmain := dilated_subbox_avg_le_pow (t_max := 2 * L) (M_cnt := 2 * L) (A := A) (E_A := E_A)
    (m := m) (K_gap := K_gap) sys hsmallR (by omega) (by omega) ht_le
    (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
    hsumB hωm hqj1 hRterm hbr
  rw [hαβ] at hmain
  rw [hsum_eq]
  rwa [div_le_iff₀ (by positivity)] at hmain

end GeneralChar2Field

end Char2Chowla.Part31c1
