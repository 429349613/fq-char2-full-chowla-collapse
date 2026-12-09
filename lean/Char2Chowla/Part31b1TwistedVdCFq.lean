import Char2Chowla.Part31aSquareReductionFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Part 31b: Quadratic ANF Twisted Multi-Fibre VdC Engine, Multiplicative-Dilation Gauge
-- Invariance Theorem over general finite char-2 fields K, and Generic Multi-Factor Dilated CRT.

namespace Char2Chowla.Part31b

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
open Char2Chowla.Part29c1
open Char2Chowla.Part31a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Quadratic ANF Phases & Twisted Multi-Fibre VdC Engine -/

/-- Degree `≤ D` Boolean ANF condition: all `(D + 1)`-fold discrete differences vanish. -/
def ANFDegLeK {V : Type*} [AddCommGroup V] (D : ℕ) (Φ : V → ZMod 2) : Prop :=
  ∀ (ds : Fin (D + 1) → V) (x : V),
    (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ i, if ε i then ds i else 0)) = 0

private def finBoolSuccEquiv31 (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun ε := (fun i => ε i.castSucc, ε (Fin.last n))
  invFun p := Fin.snoc (α := fun _ => Bool) p.1 p.2
  left_inv ε := by
    funext i; refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    ext i <;> simp

private theorem sum_fin_snoc_bool31 {V : Type*} [AddCommGroup V] {n : ℕ}
    (ds : Fin n → V) (δ : V) (ε : Fin n → Bool) (b : Bool) :
    (∑ i : Fin (n + 1), if Fin.snoc (α := fun _ => Bool) ε b i then Fin.snoc (α := fun _ => V) ds δ i else 0) =
      (∑ i : Fin n, if ε i then ds i else 0) + (if b then δ else 0) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => by simp)
  · simp

private theorem zmod2_sub_eq_add31 (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2_add_eq_zero_iff31 (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rw [← zmod2_sub_eq_add31, sub_eq_zero]

theorem anf_diff_step31 {V : Type*} [AddCommGroup V] {D : ℕ} {Φ : V → ZMod 2}
    (hΦ : ANFDegLeK (D + 1) Φ) (δ : V) :
    ANFDegLeK D (fun x => Φ (x + δ) - Φ x) := by
  intro ds x
  have h := hΦ (Fin.snoc (α := fun _ => V) ds δ) x
  rw [← Equiv.sum_comp (finBoolSuccEquiv31 (D + 1)).symm] at h
  have h1 : (∑ p : (Fin (D + 1) → Bool) × Bool,
      Φ (x + ∑ i, if (finBoolSuccEquiv31 (D + 1)).symm p i then Fin.snoc (α := fun _ => V) ds δ i else 0)) =
      ∑ ε : Fin (D + 1) → Bool, ∑ b : Bool,
        Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun b _ => ?_))
    congr 2; exact sum_fin_snoc_bool31 ds δ ε b
  rw [h1] at h
  have hpair : ∀ ε : Fin (D + 1) → Bool,
      (∑ b : Bool, Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0))) =
        Φ (x + (∑ i : Fin (D + 1), if ε i then ds i else 0) + δ) -
          Φ (x + ∑ i : Fin (D + 1), if ε i then ds i else 0) := fun ε => by
    rw [Fintype.sum_bool, zmod2_sub_eq_add31]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, add_assoc]
  simpa only [hpair] using h

theorem anf_deg_zero_const31 {V : Type*} [AddCommGroup V] {Φ : V → ZMod 2}
    (hΦ : ANFDegLeK 0 Φ) : ∀ x : V, Φ x = Φ 0 := by
  intro x
  have h := hΦ (fun _ => x) 0
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool] at h
  simp only [hfin, Equiv.coe_fn_symm_mk] at h
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  simp only [↓reduceIte, Bool.false_eq_true, zero_add, add_zero] at h
  exact (zmod2_add_eq_zero_iff31 (Φ x) (Φ 0)).mp h

theorem anf_const31 {V : Type*} [AddCommGroup V] (c : ZMod 2) : ANFDegLeK 0 (fun _ : V => c) := by
  intro _ _
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool]
  fin_cases c <;> rfl

theorem anf_zero31 {V : Type*} [AddCommGroup V] (D : ℕ) : ANFDegLeK D (fun _ : V => (0 : ZMod 2)) := by
  intro _ _; simp

theorem anf_add31 {V : Type*} [AddCommGroup V] {D : ℕ} {Φ₁ Φ₂ : V → ZMod 2}
    (h₁ : ANFDegLeK D Φ₁) (h₂ : ANFDegLeK D Φ₂) : ANFDegLeK D (fun x => Φ₁ x + Φ₂ x) := by
  intro ds x
  rw [Finset.sum_add_distrib, h₁ ds x, h₂ ds x, add_zero]

theorem anf_finset_sum31 {V ι : Type*} [AddCommGroup V] {D : ℕ} (s : Finset ι)
    (Φ : ι → V → ZMod 2) (hΦ : ∀ i ∈ s, ANFDegLeK D (Φ i)) :
    ANFDegLeK D (fun x => ∑ i ∈ s, Φ i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using anf_zero31 (V := V) D
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, Φ i x) = fun x => Φ a x + ∑ i ∈ s, Φ i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact anf_add31 (hΦ a (Finset.mem_insert_self a s)) (ih (fun i hi => hΦ i (Finset.mem_insert_of_mem hi)))

theorem abs_signZ2_31 (a : ZMod 2) : |signZ2 a| = 1 := by
  fin_cases a <;> decide

theorem signZ2_sub_val31 (a b : ZMod 2) : signZ2 a * signZ2 b = signZ2 (b - a) := by
  fin_cases a <;> fin_cases b <;> decide

theorem deltaList_signZ2_const31 {V : Type*} [AddCommGroup V] {D : ℕ}
    {ds : List V} (hlen : D ≤ ds.length) {Φ : V → ZMod 2} (hΦ : ANFDegLeK D Φ) :
    ∃ c : ℤ, |c| = 1 ∧ ∀ x : V, deltaList ds (fun y => signZ2 (Φ y)) x = c := by
  induction ds generalizing D Φ with
  | nil =>
    have hD0 : D = 0 := by simp at hlen; omega
    subst hD0
    refine ⟨signZ2 (Φ 0), abs_signZ2_31 (Φ 0), fun x => ?_⟩
    simp only [deltaList_nil, anf_deg_zero_const31 hΦ x]
  | cons δ rest ih =>
    cases D with
    | zero =>
      have hconst := anf_deg_zero_const31 hΦ
      have h1 : deltaOne δ (fun y => signZ2 (Φ y)) = fun _ => signZ2 0 := by
        ext x; unfold deltaOne; rw [signZ2_sub_val31, hconst (x + δ), hconst x, sub_self]
      rw [deltaList_cons, h1]
      exact ih (Nat.zero_le _) (anf_const31 0)
    | succ d =>
      have h1 : deltaOne δ (fun y => signZ2 (Φ y)) = fun y => signZ2 (Φ (y + δ) - Φ y) := by
        ext x; unfold deltaOne; exact signZ2_sub_val31 (Φ x) (Φ (x + δ))
      rw [deltaList_cons, h1]
      exact ih (by simp at hlen; omega) (anf_diff_step31 hΦ δ)

/-- Twisted sub-box sum `∑_{x ∈ subBox} fR x * (∏_r chiProd (B r) x) * chiProd Qstar x * (-1)^{Ψ x}`. -/
noncomputable def subBoxTwistedSumK (data : FibreSplitDataK K)
    (Ψ : (K[X] × K[X]) → ZMod 2) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    data.fR x * (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x) *
      chiProdK data.compM data.compU data.Qstar x * signZ2 (Ψ x)

private theorem listProd_weight_mul_card_31b {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons Z Zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
    calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
          ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
          ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
            (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]

private theorem listProd_union_prob_le_31b {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {α : Type*} [DecidableEq α] (Ys : List (AddSubgroup G)) (S : Finset α)
    (FullBad : List G → Prop) (StepBad : α → List G → G → Prop) (bound : α → Fin Ys.length → ℝ)
    (hpt : ∀ ds ∈ listProd Ys, (if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0)
    (hstep : ∀ P ∈ S, ∀ j : Fin Ys.length, ∀ pre : List G, pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => StepBad P pre y)).card : ℝ) ≤
        bound P j * (subgroupCard (Ys[j.1]) : ℝ)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j := by
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hunion : (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
    calc _ ≤ ∑ ds ∈ listProd Ys, ∑ P ∈ S, ∑ j : Fin Ys.length,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
      _ = ∑ P ∈ S, ∑ j : Fin Ys.length, ∑ ds ∈ listProd Ys,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]))
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ P ∈ S, ∑ j : Fin Ys.length,
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) :=
        mul_le_mul_of_nonneg_left hunion hprod_nn
    _ = ∑ P ∈ S, ∑ j : Fin Ys.length, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j :=
        Finset.sum_le_sum (fun P hP => Finset.sum_le_sum (fun j _ =>
          listProd_prefix_prob_le Ys j.1 j.2 (StepBad P) (bound P j) (hstep P hP j)))

private theorem vdc_bin_vaporization_pt_twisted_31b (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2)
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK data)) :
    let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
      (((∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) (data.x₀ + gboxValK g)) *
        (chiProdK data.compM data.compU data.Qstar (data.x₀ + gboxValK g) *
          signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
    |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) / (qK K : ℝ) ^ data.mBox| ≤
      data.E_ind +
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| := by
  intro fBQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
  let fB : (K[X] × K[X]) → ℤ := fun x => ∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x
  let fQΨ : (K[X] × K[X]) → ℤ := fun x => chiProdK data.compM data.compU data.Qstar x * signZ2 (Ψ x)
  have hdl_shift : ∀ (l : List (GBoxK K data.α data.β)) (h : (K[X] × K[X]) → ℤ) (g : GBoxK K data.α data.β),
      deltaListR l (fun u => (h (data.x₀ + gboxValK u) : ℝ)) g =
        (deltaList (l.map gboxValK) h (data.x₀ + gboxValK g) : ℝ) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons d l ih =>
      intro h g; simp only [List.map_cons, deltaListR, deltaList_cons]
      have h1 : deltaOneR d (fun u => (h (data.x₀ + gboxValK u) : ℝ)) =
          fun u => (deltaOne (gboxValK d) h (data.x₀ + gboxValK u) : ℝ) := by
        ext u; dsimp only [deltaOneR, deltaOne]; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
      rw [h1]; exact ih (deltaOne (gboxValK d) h) g
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; unfold subBoxK
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hfBQ_eq : (∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) =
      ∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) := by
    have h1 : ∀ g, deltaListR ds fBQ g =
        (deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK) fQΨ (data.x₀ + gboxValK g) : ℝ) := fun g => by
      change deltaListR ds (fun u => ((fB (data.x₀ + gboxValK u) * fQΨ (data.x₀ + gboxValK u) : ℤ) : ℝ)) g = _
      rw [hdl_shift ds (fun x => fB x * fQΨ x) g, deltaList_mul]; push_cast; rfl
    simp_rw [h1]
    exact hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ))
  rw [hfBQ_eq]
  have hfQΨ_abs : ∀ y, |fQΨ y| ≤ 1 := fun y => by
    dsimp only [fQΨ]; rw [abs_mul, abs_signZ2_31, mul_one]
    unfold chiProdK; rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun P _ => abs_chiMultiPK_le_one _ _ _ _)).trans_eq Finset.prod_const_one
  have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
      (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| ≤
      (qK K : ℝ) ^ data.mBox * data.E_ind := by
    rw [← Finset.sum_sub_distrib]
    have hpt_le : ∀ x ∈ subBoxK data.α data.β data.x₀,
        |(deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) -
          (deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤
        |(deltaList (ds.map gboxValK) fB x : ℝ) - 1| := fun x _ => by
      rw [show (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) -
        (deltaList (ds.map gboxValK) fQΨ x : ℝ) =
        ((deltaList (ds.map gboxValK) fB x : ℝ) - 1) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) by ring, abs_mul]
      have hQ1 : |(deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤ 1 := by
        exact_mod_cast deltaList_abs_le_one (ds.map gboxValK) hfQΨ_abs x
      exact (mul_le_mul_of_nonneg_left hQ1 (abs_nonneg _)).trans_eq (mul_one _)
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
    have hsum_fB : (∑ x ∈ subBoxK data.α data.β data.x₀, |(deltaList (ds.map gboxValK) fB x : ℝ) - 1|) ≤
        (qK K : ℝ) ^ data.mBox * data.E_ind := by
      have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
          (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
          δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
          δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
          δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
        intro r
        have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_length]
        have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
        have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
            frobNormSubspaceK data.α data.β (data.B r) := fun q => by
          have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
          have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
            simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using binSubgroupListK_getElem data r q
          rw [hYg] at hg
          exact (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
            ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hg⟩
        set L := ds.map gboxValK
        have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, FibreSplitDataK.kSteps]
        set i0 := 1 + 3 * r.1; set pre := L.take i0; set suf := L.drop (i0 + 3)
        have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
          have h0 := (List.take_append_drop i0 L).symm
          have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
          have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
          have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
          rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
          simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
        refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
          by simpa [L, i0] using hmem_fn ⟨0, by omega⟩,
          by simpa [L, i0, add_assoc] using hmem_fn ⟨1, by omega⟩,
          by simpa [L, i0, add_assoc] using hmem_fn ⟨2, by omega⟩⟩
        conv_lhs => rw [hsplit, List.append_assoc]
        rw [List.append_assoc]; exact List.Perm.append_left pre List.perm_append_comm
      have hl1 := lem_3step_cubic_annihilation_l1_multi_Fq data.hbal data.x₀ data.compM data.compU
        data.B data.hBm (fun r => by have := data.hBdeg r; omega) data.hB_U (ds.map gboxValK) h3
      rw [List.length_map, hlen_ds] at hl1
      have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
      have hmul_l1 : (∑ x ∈ subBoxK data.α data.β data.x₀,
          |(1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)|) ≤
          (qK K : ℝ) ^ data.mBox * data.E_ind := by
        have := mul_le_mul_of_nonneg_left hl1 hqm_pos.le
        change _ ≤ (qK K : ℝ) ^ data.mBox * _ at this
        have hcancel : (qK K : ℝ) ^ data.mBox * (1 / (qK K : ℝ) ^ (data.α + data.β)) = 1 := by
          unfold FibreSplitDataK.mBox; field_simp [hqpos.ne']
        rw [← mul_assoc, hcancel, one_mul] at this; exact this
      refine (Finset.sum_congr rfl (fun x _ => ?_)).le.trans hmul_l1
      rw [abs_sub_comm]
      have hfB_eq : deltaList (ds.map gboxValK) fB x =
          ∏ r : Fin data.t, deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x :=
        deltaList_finset_prod _ Finset.univ _ x
      rw [hfB_eq, Int.cast_prod]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_le)).trans hsum_fB
  have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
  have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
      (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤
      (qK K : ℝ) ^ data.mBox * data.E_ind +
      |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)| := by
    have := abs_add_le
      ((∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
       (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)))
      (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))
    simp only [sub_add_cancel] at this; linarith
  rw [abs_div, abs_of_pos hqm, abs_div, abs_of_pos hqm, div_le_iff₀ hqm, add_mul,
    div_mul_cancel₀ _ hqm.ne', mul_comm data.E_ind]
  exact htri

private theorem vdc_phase_vaporization_twisted_31b (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK FibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  let w : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
    (((∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) (data.x₀ + gboxValK g)) *
      (chiProdK data.compM data.compU data.Qstar (data.x₀ + gboxValK g) *
        signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
  have hw_abs : ∀ g, |w g| ≤ 1 := fun g => by
    dsimp only [w]; exact_mod_cast data.hfR_abs (data.x₀ + gboxValK g)
  have hw_inv : ∀ g y, y ∈ subgroupRK data.α data.β data.R → w (g + y) = w g := by
    intro g y hy; dsimp only [w]
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hy
    have heq : data.x₀ + gboxValK (g + y) =
        ((data.x₀ + gboxValK g).1 + data.R * t₁, (data.x₀ + gboxValK g).2 + data.R * t₂) := by
      apply Prod.ext
      · change data.x₀.1 + (g.1.1 + y.1.1) = (data.x₀.1 + g.1.1) + data.R * t₁; rw [ht₁]; ring
      · change data.x₀.2 + (g.2.1 + y.2.1) = (data.x₀.2 + g.2.1) + data.R * t₂; rw [ht₂]; ring
    rw [heq, data.hfR_inv]
  have hsum_eq : (subBoxTwistedSumK data Ψ : ℝ) = ∑ g : GBoxK K data.α data.β, w g * fBQ g := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxTwistedSumK subBoxK; rw [Int.cast_sum, Finset.sum_image]
    · refine Finset.sum_congr rfl (fun g _ => ?_)
      have hadd : (data.x₀.1 + g.1.1, data.x₀.2 + g.2.1) = data.x₀ + gboxValK g := rfl
      dsimp only [w, fBQ]; rw [hadd]; push_cast; ring
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hcs := weightedIteratedSubgroupCS (subgroupRK data.α data.β data.R) (binSubgroupListK data)
    w fBQ hw_abs hw_inv
  rw [← hsum_eq, hGcard, binSubgroupListK_length] at hcs
  have hqpos_b : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := pow_pos (qK_cast_pos (K := K)) _
  rw [abs_div, abs_of_pos hqpos_b] at hcs
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hprod_one := listProd_weight_mul_card_31b Ys
  calc (|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) / (qK K : ℝ) ^ data.mBox| := by
        simpa only [FibreSplitDataK.kSteps, Ys, List.map_cons, List.prod_cons, mul_assoc] using hcs
    _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind +
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          vdc_bin_vaporization_pt_twisted_31b data Ψ hds)) hprod_nn
    _ = data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]

private def isStabDegAt31b (data : FibreSplitDataK K) (ds : List (GBoxK K data.α data.β)) : Prop :=
  ∃ P ∈ irredSuppK data.Qstar, ∃ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    iterSymmDiff ((ds.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P)) = ∅

private def isBadStabStep31b (data : FibreSplitDataK K) (P : K[X])
    (pre : List (GBoxK K data.α data.β)) (y : GBoxK K data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let Sprev := iterSymmDiff ((pre.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))
    Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev

private theorem vdc_div_prob_bound_31b (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let YQ := subgroupFNK data.α data.β data.Qstar
    let isDivDeg : GBoxK K data.α data.β → Prop := fun d =>
      d ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK d).2
    (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤ data.divTerm := by
  intro YQ isDivDeg
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar,
        (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
    calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ irredSuppK data.Qstar,
              if δk ≠ 0 ∧ P ∣ (gboxValK δk).2 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum (fun δk _ => ?_)
          by_cases h : δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
          · rw [ite_eq_left h]; obtain ⟨h0, P, hP, hPd⟩ := h
            simpa [h0, hPd] using Finset.single_le_sum
              (f := fun Q => if δk ≠ 0 ∧ Q ∣ (gboxValK δk).2 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hP
          · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ P ∈ irredSuppK data.Qstar,
            (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxValK δk).2)).card : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun P _ => by
          exact_mod_cast Finset.card_le_card_of_injOn gboxValK (fun δk hδk => by
            have hm := Finset.mem_filter.mp hδk
            have hQmem : gboxValK δk ∈ frobNormSubspaceK data.α data.β data.Qstar :=
              (mem_frobNormSubspaceK_iff data.hbal data.hQmon (le_of_lt data.hQdeg_lt) _).mpr
                ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, (Finset.mem_filter.mp hm.1).2⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hQmem, fun h0 => hm.2.1 (gboxValK_injective h0), hm.2.2⟩))
            (fun _ _ _ _ h => gboxValK_injective h))
  calc _ ≤ (1 / (subgroupCard YQ : ℝ)) * ∑ P ∈ irredSuppK data.Qstar,
            (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ ∑ P ∈ irredSuppK data.Qstar, (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun P hP => ?_)
        have hcard := card_frobNormK_dvd_snd_le (α := data.α) (β := data.β) data.hQmon data.hQsqf hP
        have hcardR : (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) *
            (qK K : ℝ) ^ P.natDegree ≤ (subgroupCard YQ : ℝ) := by rw [hYQ_card]; exact_mod_cast hcard
        have hpow_le : (qK K : ℝ) ^ data.j₀ ≤ (qK K : ℝ) ^ P.natDegree :=
          pow_le_pow_right₀ hqge1 (le_of_lt (data.hQ_good P hP).2.2.1)
        rw [zpow_neg, zpow_natCast, one_div, inv_mul_le_iff₀ hYQpos, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.j₀)]
        exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans hcardR
    _ = data.divTerm := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

private theorem vdc_stab_fiber_bound_31b (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)]
    {P : K[X]} (hP : P ∈ irredSuppK data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : Fin (subgroupRK data.α data.β data.R :: binSubgroupListK data).length)
    (t : AdjoinRoot P) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => poleCoordK P (gboxValK y) = t)).card : ℝ) ≤
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hPr := prime_of_mem_irredSuppK hP
  have hPm := monic_of_mem_irredSuppK hP
  have hPQ : P ∣ data.Qstar := (dvd_iff_multK_pos hPm hPr data.hQmon.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  obtain ⟨tpoly, rfl⟩ := AdjoinRoot.mk_surjective t
  have hdvd_of_eq : ∀ y : GBoxK K data.α data.β, poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly →
      P ∣ frobNormMapK (gboxValK y) - tpoly ^ 2 := fun y heq => by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoordK_sq P (gboxValK y), heq, sub_self]
  have hqP_le : (qK K : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hPj0)
  rcases j with ⟨jval, hjlt⟩
  cases jval with
  | zero =>
    have hcprRP : IsCoprime data.R P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopRQ; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hcardY : (subgroupCard (Ys[0]) : ℝ) = (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      exact_mod_cast card_subgroupRK data.hRm data.hRdegA data.hRdegB
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
        qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
          ((rSubspaceK data.α data.β data.R).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy; obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hm.1).2
        have ham : a ∈ Polynomial.degreeLT K (data.α - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases ha0 : a = 0
          · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.1.2
            rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero ha0),
              Polynomial.natDegree_mul data.hRm.ne_zero ha0] at hlt
            have hnat : data.R.natDegree + a.natDegree < data.α := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree ha0]; exact_mod_cast (show a.natDegree < data.α - data.R.natDegree by omega)
        have hbm : b ∈ Polynomial.degreeLT K (data.β - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases hb0 : b = 0
          · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.2.2
            rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero hb0),
              Polynomial.natDegree_mul data.hRm.ne_zero hb0] at hlt
            have hnat : data.R.natDegree + b.natDegree < data.β := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree hb0]; exact_mod_cast (show b.natDegree < data.β - data.R.natDegree by omega)
        let _ : Fintype (Polynomial.degreeLT K (data.α - data.R.natDegree)) := fintypeDegreeLTK K _
        let _ : Fintype (Polynomial.degreeLT K (data.β - data.R.natDegree)) := fintypeDegreeLTK K _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(⟨a, ham⟩, ⟨b, hbm⟩), Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_rSubspaceK_congr_le data.hbal data.hRm hPm hcprRP data.hRdegA data.hRdegB tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - 2 * data.R.natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) = 1 := by
      have hsub : (-(↑data.mBox - 2 * ↑data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) := by
        have := data.hRdegA; have := data.hRdegB; unfold FibreSplitDataK.mBox; omega
      rw [hsub, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      rw [zpow_neg, zpow_natCast]; ring
    have hmb_nn := data.maxBinInv_nonneg
    nlinarith [hqP_le, h1eq, hdiv_eq, show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) by positivity]
  | succ j' =>
    have hj'lt : j' < 3 * data.t := by
      have hlen : (subgroupRK data.α data.β data.R :: binSubgroupListK data).length = 3 * data.t + 1 := by
        simp [binSubgroupListK_length]
      omega
    set r : Fin data.t := ⟨j' / 3, by omega⟩; set q : Fin 3 := ⟨Nat.mod j' 3, Nat.mod_lt _ (by decide)⟩
    have hYeq : Ys[j' + 1] = subgroupFNK data.α data.β (data.B r) := by
      have hidx : 3 * r.1 + q.1 = j' := Nat.div_add_mod j' 3
      simpa [Ys, hidx] using binSubgroupListK_getElem data r q
    have hBd : (data.B r).natDegree ≤ data.mBox := by have := data.hBdeg r; unfold FibreSplitDataK.mBox; omega
    have hcardY : (subgroupCard (Ys[j' + 1]) : ℝ) = (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      rw [hYeq]; exact_mod_cast card_subgroupFNK data.hbal (data.hBm r) hBd
    have hcprBP : IsCoprime (data.B r) P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopBQ r; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
        qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
          ((frobNormSubspaceK data.α data.β (data.B r)).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy
        have hBmem : y ∈ subgroupFNK data.α data.β (data.B r) := by rw [← hYeq]; exact (Finset.mem_filter.mp hm.1).2
        have hfmem : gboxValK y ∈ frobNormSubspaceK data.α data.β (data.B r) :=
          (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) hBd _).mpr
            ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hBmem⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfmem, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_frobNormK_congr_le data.hbal (data.hBm r) hPm hcprBP hBd tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - (data.B r).natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) = 1 := by
      have hsub : (-(↑data.mBox - ↑(data.B r).natDegree : ℤ)) = -((data.mBox - (data.B r).natDegree : ℕ) : ℤ) := by omega
      rw [hsub, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      rw [zpow_neg, zpow_natCast]; ring
    have hle_max := data.le_maxBinInv r
    have hRnn : (0 : ℝ) ≤ (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) := zpow_nonneg hqpos.le _
    nlinarith [hqP_le, h1eq, hdiv_eq, hle_max, hRnn,
      show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) by positivity]

private theorem vdc_stab_prob_bound_31b (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAt31b data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hpt : ∀ ds ∈ listProd Ys, (if isStabDegAt31b data ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, isBadStabStep31b data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
    intro ds hds; by_cases hst : isStabDegAt31b data ds
    · rw [ite_eq_left hst]; obtain ⟨P, hP, hIrr, hemp⟩ := hst
      let _ : Fact (Irreducible P) := ⟨hIrr⟩
      let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hUne : (poleSetK P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
      obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
      have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
      have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
      have hj_ok : ∃ h : j.1 < ds.length, isBadStabStep31b data P (ds.take j.1) ds[j.1] := by
        refine ⟨by omega, fun _ => ?_⟩
        have h1 : (((ds.map gboxValK).map (poleCoordK P)).take j.1) = ((ds.take j.1).map gboxValK).map (poleCoordK P) := by
          rw [List.map_take, List.map_take]
        have h2 : ((ds.map gboxValK).map (poleCoordK P))[j.1] = poleCoordK P (gboxValK ds[j.1]) := by simp
        rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
      have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStep31b data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
        have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
          if ∃ h : i.1 < ds.length, isBadStabStep31b data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
        rwa [ite_eq_left hj_ok] at hterm
      exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStep31b data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
    · rw [ite_eq_right hst]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hstep : ∀ P ∈ irredSuppK data.Qstar, ∀ j : Fin Ys.length, ∀ pre : List (GBoxK K data.α data.β),
      pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStep31b data P pre y)).card : ℝ) ≤
        ((2 : ℝ) ^ j.1 * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) *
          (subgroupCard (Ys[j.1]) : ℝ) := by
    intro P hP j pre hpre
    have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    set Yj : Finset (GBoxK K data.α data.β) := Finset.univ.filter (· ∈ Ys[j.1])
    set Sprev := iterSymmDiff ((pre.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))
    refine (Nat.cast_le.mpr (Finset.card_le_card (fun y hy => by
      have hm := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hm.1, hm.2 hIrr⟩))).trans ?_
    by_cases hne : Sprev.Nonempty
    · have hstab_card : (poleStab Sprev).card ≤ 2 ^ j.1 * data.L := by
        calc (poleStab Sprev).card ≤ Sprev.card := card_poleStab_le hne
          _ ≤ 2 ^ ((pre.map gboxValK).map (poleCoordK P)).length * (poleSetK P (data.compU P)).card := card_iterSymmDiff_le _ _
          _ ≤ 2 ^ j.1 * data.L := by
              rw [List.length_map, List.length_map, hpre]
              exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
      have hunion : (Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev)).card ≤
          ∑ t ∈ poleStab Sprev, (Yj.filter (fun y => poleCoordK P (gboxValK y) = t)).card := by
        refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
        have hm := Finset.mem_filter.mp hy
        exact Finset.mem_biUnion.mpr ⟨poleCoordK P (gboxValK y), hm.2.2, Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
      have hsumR : ((Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev)).card : ℝ) ≤
          ∑ t ∈ poleStab Sprev, ((Yj.filter (fun y => poleCoordK P (gboxValK y) = t)).card : ℝ) :=
        (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
      set B := ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard (Ys[j.1]) : ℝ)
      have hBnn : 0 ≤ B := mul_nonneg
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
        (Nat.cast_nonneg _)
      calc _ ≤ ∑ _t ∈ poleStab Sprev, B := hsumR.trans (Finset.sum_le_sum (fun t _ => vdc_stab_fiber_bound_31b data hP j t))
        _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ j.1 * (data.L : ℝ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hstab_card) hBnn
        _ = _ := by dsimp only [B]; ring
    · have hemp : Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (Finset.mem_filter.mp hy).2.1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg))
        (Nat.cast_nonneg _)
  have hmain := listProd_union_prob_le_31b Ys (irredSuppK data.Qstar) (isStabDegAt31b data) (isBadStabStep31b data)
    (fun _ j => (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))
    hpt hstep
  have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
    have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
    have hsum : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) = (2 : ℝ) ^ Ys.length - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => (2 : ℝ) ^ n)]
      have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) Ys.length; linarith
    rw [hsum, hlen]; linarith
  have hnn : 0 ≤ (data.L : ℝ) * ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
      (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
  have hsum_j : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) =
      (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine hmain.trans ?_; simp_rw [hsum_j, Finset.sum_const, nsmul_eq_mul]
  unfold FibreSplitDataK.stabTerm FibreSplitDataK.omegaStar
  calc _ ≤ ((irredSuppK data.Qstar).card : ℝ) * ((2 : ℝ) ^ data.kSteps * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem vdc_final_Qstar_twisted_31b (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegLeK 2 Ψ) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set YQ := subgroupFNK data.α data.β data.Qstar
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQ_card_filt : ((Finset.univ.filter (· ∈ YQ)).card : ℝ) = (subgroupCard YQ : ℝ) := rfl
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK FibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card_31b Ys
  have hLP_ne : (listProd Ys).Nonempty := Finset.card_pos.mp (by
    by_contra hle; push Not at hle
    have h0 : ((listProd Ys).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle
    rw [h0, mul_zero] at hprod_one; norm_num at hprod_one)
  have hLP_pos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by exact_mod_cast hLP_ne.card_pos
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod =
      1 / ((listProd Ys).card : ℝ) := by rw [eq_div_iff hLP_pos.ne']; exact hprod_one
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod := by rw [hprod_eq_inv]; positivity
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxK; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK ++ [gboxValK δk])
                  (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => ?_)) (by positivity)
    let fds : GBoxK K data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxValK)
        (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) (data.x₀ + gboxValK g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    rw [hsum_box (fun x => (deltaList (ds.map gboxValK)
      (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ))] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_)
    have hlen2 : 2 ≤ (ds.map gboxValK ++ [gboxValK δk]).length := by
      rw [List.length_append, List.length_map, mem_listProd_length hds]
      simp [Ys, binSubgroupListK_length]
    obtain ⟨c, hc1, hc_eq⟩ := deltaList_signZ2_const31 hlen2 hΨ
    have heq_in : ∀ g, deltaOneR δk fds g =
        (c : ℝ) * (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK data.compM data.compU data.Qstar) (data.x₀ + gboxValK g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]
      rw [show ((deltaList (ds.map gboxValK)
            (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) (data.x₀ + gboxValK (g + δk)) : ℝ)) =
          (deltaList (ds.map gboxValK ++ [gboxValK δk])
            (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) (data.x₀ + gboxValK g) : ℝ) by
        rw [deltaList_append, deltaList_cons, deltaList_nil]; unfold deltaOne
        rw [gboxValK_add, ← add_assoc]; push_cast; rfl]
      rw [deltaList_mul, hc_eq]; push_cast; ring
    simp_rw [heq_in]
    rw [← Finset.mul_sum, hsum_box (fun x =>
      (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)),
      mul_div_assoc, abs_mul, show |(c : ℝ)| = 1 by exact_mod_cast hc1, one_mul]
  let isDivDeg : GBoxK K data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
  have hpt_strata : ∀ ds ∈ listProd Ys, ∀ δk ∈ Finset.univ.filter (· ∈ YQ),
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤
      (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
        (if isStabDegAt31b data ds then (1 : ℝ) else 0) + data.walshTerm := by
    intro ds hds δk hδk
    have htriv : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤ 1 := by
      have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
      rw [abs_div, abs_of_pos hqm, div_le_one hqm]
      calc _ ≤ ∑ _x ∈ subBoxK data.α data.β data.x₀, (1 : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by
              have h1 : ∀ y, |chiProdK data.compM data.compU data.Qstar y| ≤ 1 := fun y => by
                unfold chiProdK; rw [Finset.abs_prod]
                exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)).trans_eq Finset.prod_const_one
              exact_mod_cast deltaList_abs_le_one _ h1 x))
        _ = (qK K : ℝ) ^ data.mBox := by simp [card_subBoxK, FibreSplitDataK.mBox]
    have hw_nn : 0 ≤ data.walshTerm := by
      unfold FibreSplitDataK.walshTerm; exact mul_nonneg (pow_nonneg (by positivity) _) (zpow_nonneg hqpos.le _)
    by_cases h0 : δk = 0
    · rw [ite_eq_left h0]
      have h1 : 0 ≤ if isDivDeg δk then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ if isStabDegAt31b data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hdiv : isDivDeg δk
      · rw [ite_eq_left hdiv, ite_eq_right h0]
        have h2 : 0 ≤ if isStabDegAt31b data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases hst : isStabDegAt31b data ds
        · rw [ite_eq_left hst, ite_eq_right h0, ite_eq_right hdiv]; linarith
        · have hku : data.Qstar ∣ frobNormMapK (gboxValK δk) := (Finset.mem_filter.mp hδk).2
          have hgood : ∀ P ∈ irredSuppK data.Qstar,
              P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧ (data.compU P).card ≤ data.L ∧
              (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
              ¬ (P ∣ (gboxValK δk).2) ∧
              ∀ (hIrr : Irreducible P),
                let _ : Fact (Irreducible P) := ⟨hIrr⟩
                let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
                let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
                (iterSymmDiff ((ds.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))).Nonempty := by
            intro P hP; obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
            exact ⟨hP1, hP2, hUL, hUinj, fun hPd => hdiv ⟨h0, P, hP, hPd⟩,
              fun hIrr => Finset.nonempty_iff_ne_empty.mpr (fun hemp => hst ⟨P, hP, hIrr, hemp⟩)⟩
          have hlen_ds : (ds.map gboxValK).length = data.kSteps := by
            rw [List.length_map, mem_listProd_length hds]; simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
          have hb := abs_subBoxK_delta_chiProdK_le data.x₀ data.compM data.compU
            data.hQmon data.hQsqf data.hQdegA data.hQdegB (ds.map gboxValK) (gboxValK δk) hku hgood
          rw [hlen_ds] at hb
          have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
          have hbr : |(∑ x ∈ subBoxK data.α data.β data.x₀,
              (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
            (qK K : ℝ) ^ data.mBox| ≤ data.walshTerm := by
            rw [abs_div, abs_of_pos hqm, div_le_iff₀ hqm]
            refine hb.trans_eq ?_; unfold FibreSplitDataK.walshTerm FibreSplitDataK.omegaStar FibreSplitDataK.mBox
            have hle : data.Qstar.natDegree ≤ data.α + data.β := le_of_lt data.hQdeg_lt
            have hsub_int : (-(↑(data.α + data.β) - ↑data.Qstar.natDegree : ℤ)) =
                -((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ) := by omega
            have hpow : (qK K : ℝ) ^ (-((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ)) *
                (qK K : ℝ) ^ (data.α + data.β) = (qK K : ℝ) ^ data.Qstar.natDegree := by
              rw [zpow_neg, zpow_natCast, show (qK K : ℝ) ^ (data.α + data.β) =
                (qK K : ℝ) ^ (data.α + data.β - data.Qstar.natDegree) * (qK K : ℝ) ^ data.Qstar.natDegree by
                  rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp [hqpos.ne']
            rw [hsub_int]
            linear_combination (((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ (irredSuppK data.Qstar).card) * hpow.symm
          rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; linarith
  have hdiag : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold FibreSplitDataK.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold FibreSplitDataK.mBox at *; omega
    rw [hsub, zpow_neg, zpow_natCast, one_div]
  have hdiv_b := vdc_div_prob_bound_31b data
  have hstab_b := vdc_stab_prob_bound_31b data
  have havg_const : ∀ c : ℝ, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAt31b data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => hpt_strata ds hds δk hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAt31b data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

/-- **Quadratic-ANF Twisted Multi-Fibre VdC Theorem over `K[X]`**:
identical bound to `Part27b1.prop_multifibre_vdc_Fq`, with zero extra differencing steps. -/
theorem prop_multifibre_vdc_twisted_Fq (data : FibreSplitDataK K)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegLeK 2 Ψ) :
    (|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let _ : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  have h1 := vdc_phase_vaporization_twisted_31b data Ψ
  have h2 := vdc_final_Qstar_twisted_31b data hΨ
  exact h1.trans (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le h2))

/-- Power-decay bound for `subBoxTwistedSumK` reusing `Part29c1.vdc_rhs_split_le_pow` and `vdc_walsh_root_le_const_div_pow`. -/
theorem subBoxTwistedSumK_avg_le_pow {t_max M_cnt A E_A m K_gap : ℕ}
    (data : FibreSplitDataK K) {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegLeK 2 Ψ)
    (hL : 1 ≤ data.L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    (ht : data.t ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hB_large : ∀ r : Fin data.t, ∀ P ∈ irredSuppK (data.B r), data.j₀ < P.natDegree)
    (hsumB : (∑ r : Fin data.t, (irredSuppK (data.B r)).card) ≤ M_cnt * m)
    (hωm : data.omegaStar ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(data.j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      (data.omegaStar ≤ 2 ∧ K_gap ≤ data.mBox - data.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ data.mBox ∧ data.mBox / 6 - 1 ≤ data.mBox - data.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    |(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      vdcPowConst t_max data.L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hpow_le := prop_multifibre_vdc_twisted_Fq data hΨ
  have hbase_nn : 0 ≤ |(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox := by positivity
  have h2k_ne : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0 := by positivity
  have hbase : |(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
    calc |(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox
        = ((|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)) ^
            (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox),
            ← Real.rpow_mul hbase_nn, mul_one_div_cancel h2k_ne, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hbase_nn _) hpow_le (by positivity)
  set r := data.mBox - data.Qstar.natDegree
  have hE_ind : data.E_ind ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold FibreSplitDataK.E_ind
    have hsum_le : (∑ i : Fin data.t, ∑ P ∈ irredSuppK (data.B i), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin data.t, ∑ _P ∈ irredSuppK (data.B i), (qK K : ℝ) ^ (-(data.j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := hB_large i P hP
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin data.t, (irredSuppK (data.B i)).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (data.kSteps - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by unfold FibreSplitDataK.kSteps; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_le : data.maxBinInv ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold FibreSplitDataK.maxBinInv
    have aux : ∀ s : Finset (Fin data.t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd : (data.B a).natDegree + data.j₀ ≤ data.mBox := data.hBdeg a
        have hsub : (-(↑data.mBox - ↑(data.B a).natDegree : ℤ)) =
            -((data.mBox - (data.B a).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((data.mBox - (data.B a).natDegree : ℕ) : ℤ)) ≤
            (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -(r : ℤ) := by
    have : data.Qstar.natDegree < data.mBox := data.hQdeg_lt
    dsimp only [r]; omega
  have h2R : 2 * data.R.natDegree ≤ data.mBox := by
    unfold FibreSplitDataK.mBox; have := data.hRdegA; have := data.hRdegB; omega
  have hE_nn : 0 ≤ data.E_ind := by
    unfold FibreSplitDataK.E_ind
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _)))
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := data.L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := data.mBox) (j₀ := data.j₀) (t := data.t)
    (ω := data.omegaStar) (r := r) (Rdeg := data.R.natDegree)
    hL hM hm1 ht hE hωm h2R hE_nn data.maxBinInv_nonneg hE_ind hmaxB_le hj0 hRterm
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : (data.omegaStar ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (data.omegaStar * data.j₀ ≤ data.mBox ∧ 48 ≤ data.mBox ∧ data.mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · have hQ_large : ∀ P ∈ irredSuppK data.Qstar, data.j₀ < P.natDegree := fun P hP =>
        (data.hQ_good P hP).2.2.1
      exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree data.hQmon hQ_large).trans (le_of_lt data.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := data.L)
    (A := A) (E_A := E_A) (m := m) (mBox := data.mBox) (j₀ := data.j₀) (K_gap := K_gap)
    (t := data.t) (ω := data.omegaStar) (r := r) hL hm1 ht hE' hbr
  have hEq : (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
      (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) =
      (data.E_ind + Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        (data.omegaStar : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (data.omegaStar : ℝ) * (2 : ℝ) ^ (3 * data.t + 1) * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) +
            data.maxBinInv) +
        ((2 : ℝ) ^ ((3 * data.t + 1) + 1) * (data.L : ℝ)) ^ data.omegaStar * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ (3 * data.t + 1) : ℕ) : ℝ)) := by
    unfold FibreSplitDataK.diagTerm FibreSplitDataK.divTerm FibreSplitDataK.stabTerm
      FibreSplitDataK.walshTerm FibreSplitDataK.kSteps
    simp only [hQsub]
  rw [hEq] at hbase
  calc _ ≤ vdcTailConst t_max data.L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max data.L / (m : ℝ) ^ A :=
        hbase.trans (hsplit.trans (add_le_add le_rfl hw))
    _ = vdcPowConst t_max data.L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring


end GeneralChar2Field

end Char2Chowla.Part31b
