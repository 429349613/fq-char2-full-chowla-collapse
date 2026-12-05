/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part18b1OddDegFiveNinths
import Char2Chowla.Part18b2OddDegFiveNinthsComplete

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 18b3: Even-Degree Real `M_κ` `(O4)` and Parity-Free Local `L¹ ≤ 5/9` Bound

Formalizes **Open Problem `(O4)`** (100% real integer proof for even degree `2 ∣ P.natDegree`,
`q = 2^f ≥ 4`, `3 ∣ q - 1`; ZERO complex numbers, ZERO cubic characters, ZERO Dickson axioms)
and combines it with `Part18b2OddDegFiveNinthsComplete` to prove the **parity-free** universal
local `L¹ ≤ 5/9` Walsh bound for ALL monic irreducible `P ∈ (ZMod 2)[X]` (`P ∥ F₁`, `P ∤ h₀`).
Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part18b3

open Finset Polynomial

/-! ## §1. `ZMod 3` helpers, cube cosets, Gauss periods `K_κ`, and real Parseval `G² = q` -/

section ZMod3Helpers
private lemma zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k
  · left; rfl
  · right; left; rfl
  · right; right; rfl
private lemma zmod3_two_mul_two (k : ZMod 3) : 2 * (2 * k) = k := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> decide
private lemma zmod3_one_ne_zero : (1 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_two_mul_two_eq_one : (2 : ZMod 3) * 2 = 1 := by decide
private lemma zmod3_sum (f : ZMod 3 → ℤ) : (∑ k : ZMod 3, f k) = f 0 + f 1 + f 2 := Fin.sum_univ_three f

end ZMod3Helpers

section RealParsevalAndCosets

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical
omit [Fintype E] in private lemma char2_two : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
omit [Fintype E] in private lemma eq_of_add_zero {a b : E} (h : a + b = 0) : a = b :=
  (Char2Chowla.Part17b.add_eq_zero_iff_eq a b).mp h
omit [Fintype E] in private lemma add_cancel_l (a b : E) : a + (a + b) = b := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
omit [Fintype E] in private lemma add_eq_iff {a b c : E} : a + b = c ↔ a = b + c :=
  ⟨fun h => by rw [← h, add_comm a b, add_cancel_l],
   fun h => by rw [h, add_comm b c, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
private lemma rt2_sq (x : E) : (Part2.frobEquiv E).symm (x ^ 2) = x := (Part2.frobEquiv E).symm_apply_apply x
private lemma rt2_ne_zero {z : E} (hz : z ≠ 0) : (Part2.frobEquiv E).symm z ≠ 0 := fun h0 =>
  hz (by rw [← Part2.frobEquiv_symm_sq z, h0]; ring)
private lemma rt2_eq_zero_iff (z : E) : (Part2.frobEquiv E).symm z = 0 ↔ z = 0 :=
  ⟨fun h => by rw [← Part2.frobEquiv_symm_sq z, h]; ring, by rintro rfl; simpa using rt2_sq (0 : E)⟩
private lemma tr_rt2 (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (x : E) :
    tr ((Part2.frobEquiv E).symm x) = tr x := by
  rw [← htr_sq ((Part2.frobEquiv E).symm x), Part2.frobEquiv_symm_sq]
omit [Fintype E] in private lemma as_eq_iff (y y0 : E) : y ^ 2 + y = y0 ^ 2 + y0 ↔ y = y0 ∨ y = y0 + 1 := by
  have h2 : (2 : E) = 0 := char2_two
  have hfac : (y + y0) * (y + y0 + 1) = (y ^ 2 + y) + (y0 ^ 2 + y0) := by linear_combination (y * y0) * h2
  constructor
  · intro hy
    rcases mul_eq_zero.mp (by rw [hfac, hy, CharTwo.add_self_eq_zero]) with ha | hb
    · left; exact eq_of_add_zero ha
    · right; exact eq_of_add_zero (by linear_combination hb)
  · rintro (rfl | rfl)
    · rfl
    · linear_combination (y0 + 1) * h2

/-- Artin–Schreier fibre size: `#{y : y² + y = u}` is `2` if `tr u = 0` and `0` otherwise. -/
lemma card_as_fiber (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0) (u : E) :
    (Finset.univ.filter (fun y : E => y ^ 2 + y = u)).card = if tr u = 0 then 2 else 0 := by
  by_cases hu : tr u = 0
  · simp only [hu, ↓reduceIte]
    obtain ⟨y0, hy0⟩ := (Part18b2.artin_schreier_surj_ker_tr tr htr_sq htr_ne u).mp hu
    have hset : Finset.univ.filter (fun y : E => y ^ 2 + y = u) = {y0, y0 + 1} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, ← hy0, as_eq_iff]
    rw [hset, Finset.card_pair (fun h => one_ne_zero (add_eq_left.mp h.symm))]
  · simp only [hu, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy; exact hu (hy ▸ Part2.tr_artin_schreier_zero tr htr_sq y)
lemma exists_omega (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0) : ∃ ω : E, ω ^ 2 + ω = 1 :=
  (Part18b2.artin_schreier_surj_ker_tr tr htr_sq htr_ne 1).mp htr1
omit [Fintype E] in lemma omega_props {ω : E} (hω : ω ^ 2 + ω = 1) :
    ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω ∧ ω ^ 3 = 1 := by
  have hω0 : ω ≠ 0 := fun h => by rw [h] at hω; norm_num at hω
  have hω1 : ω ≠ 1 := fun h => by rw [h, one_pow, CharTwo.add_self_eq_zero] at hω; exact zero_ne_one hω
  have hωsq : ω ^ 2 = ω + 1 := add_eq_iff.mp hω
  exact ⟨hω0, hω1, fun h => hω0 (add_eq_right.mp (hωsq.symm.trans h)),
    fun h => one_ne_zero (add_eq_left.mp (hωsq.symm.trans h)), by linear_combination ω * hωsq + hω⟩
omit [Fintype E] in lemma cube_eq_iff_omega {ω x y : E} (hω : ω ^ 2 + ω = 1) :
    y ^ 3 = x ^ 3 ↔ y = x ∨ y = ω * x ∨ y = ω ^ 2 * x := by
  have h2 : (2 : E) = 0 := char2_two
  obtain ⟨_, _, _, _, hω3⟩ := omega_props hω
  have hfac : (y + x) * (y + ω * x) * (y + ω ^ 2 * x) = y ^ 3 + x ^ 3 := by
    linear_combination (y ^ 2 * x + y * x ^ 2) * hω + (y * x ^ 2 + x ^ 3) * hω3 + (y ^ 2 * x + y * x ^ 2) * h2
  constructor
  · intro h
    rcases mul_eq_zero.mp (by rw [hfac, h, CharTwo.add_self_eq_zero]) with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2'
      · left; exact eq_of_add_zero h1
      · right; left; exact eq_of_add_zero h2'
    · right; right; exact eq_of_add_zero h3
  · rintro (rfl | rfl | rfl)
    · rfl
    · rw [mul_pow, hω3, one_mul]
    · rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]

/-- The set of nonzero cubes `C₀ = {y³ : y ≠ 0}`. -/
noncomputable def C0 : Finset E := ((Finset.univ : Finset E).erase 0).image (fun y : E => y ^ 3)
omit [CharP E 2] in lemma mem_C0_iff {x : E} : x ∈ (C0 : Finset E) ↔ ∃ y : E, y ≠ 0 ∧ y ^ 3 = x := by simp [C0]
omit [CharP E 2] in lemma C0_ne_zero {x : E} (hx : x ∈ (C0 : Finset E)) : x ≠ 0 := by
  rcases mem_C0_iff.mp hx with ⟨y, hy, rfl⟩; exact pow_ne_zero 3 hy
omit [CharP E 2] in lemma one_mem_C0 : (1 : E) ∈ (C0 : Finset E) := mem_C0_iff.mpr ⟨1, one_ne_zero, one_pow 3⟩
lemma card_cube_fiber_eq_three {ω c : E} (hω : ω ^ 2 + ω = 1) (hc : c ∈ (C0 : Finset E)) :
    (Finset.univ.filter (fun y : E => y ^ 3 = c)).card = 3 := by
  rcases mem_C0_iff.mp hc with ⟨x, hx, rfl⟩
  obtain ⟨_, hω1, hω21, hω2ω, _⟩ := omega_props hω
  have hset : Finset.univ.filter (fun y : E => y ^ 3 = x ^ 3) = {x, ω * x, ω ^ 2 * x} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; exact cube_eq_iff_omega hω
  have hn1 : x ∉ ({ω * x, ω ^ 2 * x} : Finset E) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hω1 (mul_right_cancel₀ hx (by simpa using h.symm)),
      fun h => hω21 (mul_right_cancel₀ hx (by simpa using h.symm))⟩
  have hn2 : ω * x ∉ ({ω ^ 2 * x} : Finset E) := by
    simp only [Finset.mem_singleton]; exact fun h => hω2ω (mul_right_cancel₀ hx h.symm)
  rw [hset, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton]
lemma three_mul_card_C0 {ω : E} (hω : ω ^ 2 + ω = 1) : 3 * (C0 : Finset E).card = Fintype.card E - 1 := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun y : E => y ^ 3) (s := (Finset.univ : Finset E).erase 0) (t := (C0 : Finset E))
    (fun y hy => Finset.mem_image_of_mem _ hy)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hfib
  have hcongr : ∀ c ∈ (C0 : Finset E),
      (((Finset.univ : Finset E).erase 0).filter (fun y : E => y ^ 3 = c)).card = 3 := fun c hc => by
    have heq : ((Finset.univ : Finset E).erase 0).filter (fun y : E => y ^ 3 = c) =
        Finset.univ.filter (fun y : E => y ^ 3 = c) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => C0_ne_zero hc (by rw [← h, h0]; ring), h⟩⟩
    rw [heq]; exact card_cube_fiber_eq_three hω hc
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul] at hfib; omega
lemma four_le_card_of_omega {ω : E} (hω : ω ^ 2 + ω = 1) : 4 ≤ Fintype.card E := by
  have h3 := three_mul_card_C0 hω
  have hpos : 1 ≤ (C0 : Finset E).card := Finset.card_pos.mpr ⟨1, one_mem_C0⟩; omega
lemma exists_noncube {ω : E} (hω : ω ^ 2 + ω = 1) : ∃ g : E, g ≠ 0 ∧ g ∉ (C0 : Finset E) := by
  have h3 := three_mul_card_C0 hω; have h4 := four_le_card_of_omega hω
  have hlt : (C0 : Finset E).card < ((Finset.univ : Finset E).erase 0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨g, hgm, hgnc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨g, (Finset.mem_erase.mp hgm).1, hgnc⟩

/-- The three cubic cosets `C_k = g^k · C₀` indexed by `k : ZMod 3`. -/
noncomputable def Cset (g : E) (k : ZMod 3) : Finset E := (C0 : Finset E).image (fun x => g ^ k.val * x)
omit [CharP E 2] in lemma mem_Cset_iff {g : E} {k : ZMod 3} {x : E} :
    x ∈ Cset g k ↔ ∃ y : E, y ≠ 0 ∧ g ^ k.val * y ^ 3 = x := by
  simp only [Cset, Finset.mem_image, mem_C0_iff]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y ^ 3, ⟨y, hy, rfl⟩, rfl⟩
omit [CharP E 2] in lemma Cset_zero (g : E) : Cset g 0 = (C0 : Finset E) := by ext x; simp [mem_Cset_iff, mem_C0_iff]
omit [CharP E 2] in lemma Cset_ne_zero {g : E} (hg : g ≠ 0) {k : ZMod 3} {x : E} (hx : x ∈ Cset g k) : x ≠ 0 := by
  rcases mem_Cset_iff.mp hx with ⟨y, hy, rfl⟩; exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero 3 hy)
omit [CharP E 2] in lemma Cset_card {g : E} (hg : g ≠ 0) (k : ZMod 3) : (Cset g k).card = (C0 : Finset E).card :=
  Finset.card_image_of_injective _ (fun _ _ hab => mul_left_cancel₀ (pow_ne_zero k.val hg) hab)
omit [CharP E 2] in lemma Cset_mul_mem {g : E} (hg : g ≠ 0) {i j : ZMod 3} {x y : E}
    (hx : x ∈ Cset g i) (hy : y ∈ Cset g j) : x * y ∈ Cset g (i + j) := by
  rcases mem_Cset_iff.mp hx with ⟨a, ha, rfl⟩; rcases mem_Cset_iff.mp hy with ⟨b, hb, rfl⟩
  rw [mem_Cset_iff]
  rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl
  · exact ⟨a * b, mul_ne_zero ha hb, by change g ^ 0 * _ = g ^ 0 * _ * (g ^ 0 * _); ring⟩
  · exact ⟨a * b, mul_ne_zero ha hb, by change g ^ 1 * _ = g ^ 0 * _ * (g ^ 1 * _); ring⟩
  · exact ⟨a * b, mul_ne_zero ha hb, by change g ^ 2 * _ = g ^ 0 * _ * (g ^ 2 * _); ring⟩
  · exact ⟨a * b, mul_ne_zero ha hb, by change g ^ 1 * _ = g ^ 1 * _ * (g ^ 0 * _); ring⟩
  · exact ⟨a * b, mul_ne_zero ha hb, by change g ^ 2 * _ = g ^ 1 * _ * (g ^ 1 * _); ring⟩
  · exact ⟨g * a * b, mul_ne_zero (mul_ne_zero hg ha) hb, by change g ^ 0 * _ = g ^ 1 * _ * (g ^ 2 * _); ring⟩
  · exact ⟨a * b, mul_ne_zero ha hb, by change g ^ 2 * _ = g ^ 2 * _ * (g ^ 0 * _); ring⟩
  · exact ⟨g * a * b, mul_ne_zero (mul_ne_zero hg ha) hb, by change g ^ 0 * _ = g ^ 2 * _ * (g ^ 1 * _); ring⟩
  · exact ⟨g * a * b, mul_ne_zero (mul_ne_zero hg ha) hb, by change g ^ 1 * _ = g ^ 2 * _ * (g ^ 2 * _); ring⟩
omit [CharP E 2] in lemma Cset_inv_mem {g : E} (hg : g ≠ 0) {i : ZMod 3} {x : E} (hx : x ∈ Cset g i) :
    x⁻¹ ∈ Cset g (-i) := by
  rcases mem_Cset_iff.mp hx with ⟨a, ha, rfl⟩; rw [mem_Cset_iff]
  rcases zmod3_cases i with rfl | rfl | rfl
  · exact ⟨a⁻¹, inv_ne_zero ha, by change g ^ 0 * _ = (g ^ 0 * _)⁻¹; field_simp [ha]⟩
  · exact ⟨(g * a)⁻¹, inv_ne_zero (mul_ne_zero hg ha), by change g ^ 2 * _ = (g ^ 1 * _)⁻¹; field_simp [hg, ha]⟩
  · exact ⟨(g * a)⁻¹, inv_ne_zero (mul_ne_zero hg ha), by change g ^ 1 * _ = (g ^ 2 * _)⁻¹; field_simp [hg, ha]⟩
omit [CharP E 2] in lemma Cset_sq_mem {g : E} (hg : g ≠ 0) {i : ZMod 3} {x : E} (hx : x ∈ Cset g i) :
    x ^ 2 ∈ Cset g (2 * i) := by have h := Cset_mul_mem hg hx hx; rwa [← sq, ← two_mul] at h
lemma Cset_rt2_mem {g : E} (hg : g ≠ 0) {i : ZMod 3} {x : E} (hx : x ∈ Cset g i) :
    (Part2.frobEquiv E).symm x ∈ Cset g (2 * i) := by
  set c := (Part2.frobEquiv E).symm x
  have hc0 : c ≠ 0 := rt2_ne_zero (Cset_ne_zero hg hx)
  have hc3 : c ^ 3 ∈ Cset g 0 := by rw [Cset_zero]; exact mem_C0_iff.mpr ⟨c, hc0, rfl⟩
  have hprod := Cset_mul_mem hg (Cset_sq_mem hg hx) (Cset_inv_mem hg hc3)
  have heq : x ^ 2 * (c ^ 3)⁻¹ = c := by
    rw [← Part2.frobEquiv_symm_sq x]; change (c ^ 2) ^ 2 * (c ^ 3)⁻¹ = c; field_simp [hc0]
  simpa [heq] using hprod
omit [CharP E 2] in lemma Cset_disjoint {g : E} (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E))
    {i j : ZMod 3} (hij : i ≠ j) : Disjoint (Cset g i) (Cset g j) := by
  rw [Finset.disjoint_left]; intro x hxi hxj
  have hmul : x * x⁻¹ ∈ Cset g (i + (-j)) := Cset_mul_mem hg hxi (Cset_inv_mem hg hxj)
  rw [mul_inv_cancel₀ (Cset_ne_zero hg hxi)] at hmul
  rcases mem_Cset_iff.mp hmul with ⟨a, ha, ha1⟩
  have hne0 : i + (-j) ≠ 0 := fun h0 => hij (by simpa using congrArg (· + j) h0)
  rcases zmod3_cases (i + (-j)) with hd | hd | hd
  · exact hne0 hd
  · rw [hd] at ha1; change g ^ 1 * a ^ 3 = 1 at ha1; rw [pow_one] at ha1
    apply hgnc; rw [mem_C0_iff]; exact ⟨a⁻¹, inv_ne_zero ha, by field_simp [ha]; linear_combination -ha1⟩
  · rw [hd] at ha1; change g ^ 2 * a ^ 3 = 1 at ha1
    apply hgnc; rw [mem_C0_iff]; exact ⟨g * a, mul_ne_zero hg ha, by linear_combination g * ha1⟩
lemma Cset_biUnion_eq_erase_zero {ω g : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) :
    Finset.univ.biUnion (fun k : ZMod 3 => Cset g k) = (Finset.univ : Finset E).erase 0 := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
    exact Finset.mem_erase.mpr ⟨Cset_ne_zero hg hxk, Finset.mem_univ _⟩
  · rw [Finset.card_biUnion (fun _ _ _ _ hij => Cset_disjoint hg hgnc hij)]
    simp_rw [Cset_card hg]; rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, three_mul_card_C0 hω,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
lemma exists_coset_of_ne_zero {ω g x : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0)
    (hgnc : g ∉ (C0 : Finset E)) (hx : x ≠ 0) : ∃ k : ZMod 3, x ∈ Cset g k := by
  have hmem : x ∈ (Finset.univ : Finset E).erase 0 := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  rw [← Cset_biUnion_eq_erase_zero hω hg hgnc] at hmem
  rcases Finset.mem_biUnion.mp hmem with ⟨k, _, hxk⟩; exact ⟨k, hxk⟩
lemma sum_erase_zero_eq_sum_Cset {ω g : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0)
    (hgnc : g ∉ (C0 : Finset E)) (f : E → ℤ) :
    (∑ x ∈ (Finset.univ : Finset E).erase 0, f x) = ∑ k : ZMod 3, ∑ x ∈ Cset g k, f x := by
  rw [← Cset_biUnion_eq_erase_zero hω hg hgnc]
  exact Finset.sum_biUnion (fun _ _ _ _ hij => Cset_disjoint hg hgnc hij)

/-- The real integer cubic Gauss periods `K_k = ∑_{x ∈ C_k} (-1)^{tr x}` and `G = K₀ - K₁`. -/
noncomputable def Kperiod (tr : E →+ ZMod 2) (g : E) (k : ZMod 3) : ℤ := ∑ x ∈ Cset g k, Part2.signZ2 (tr x)
noncomputable def Gval (tr : E →+ ZMod 2) (g : E) : ℤ := Kperiod tr g 0 - Kperiod tr g 1
lemma Kperiod_one_eq_two (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    {g : E} (hg : g ≠ 0) : Kperiod tr g 1 = Kperiod tr g 2 :=
  Finset.sum_bij (fun x _ => x ^ 2) (fun _ hx => by simpa using Cset_sq_mem hg hx)
    (fun _ _ _ _ h => (Part2.frobEquiv E).injective h)
    (fun y hy => ⟨(Part2.frobEquiv E).symm y,
      by have h := Cset_rt2_mem hg hy; rwa [zmod3_two_mul_two_eq_one] at h, Part2.frobEquiv_symm_sq y⟩)
    (fun _ _ => by rw [htr_sq])
lemma three_Kperiod_eq_Gval (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) {ω g : E} (hω : ω ^ 2 + ω = 1)
    (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) :
    1 + 3 * Kperiod tr g 0 = 2 * Gval tr g ∧
      1 + 3 * Kperiod tr g 1 = -Gval tr g ∧ 1 + 3 * Kperiod tr g 2 = -Gval tr g := by
  have hsum0 : (∑ x : E, Part2.signZ2 (tr x)) = 0 := by simpa [one_mul] using Part2.sum_signZ2_mul tr htr_ne 1
  have hsplit := Finset.add_sum_erase Finset.univ (fun x : E => Part2.signZ2 (tr x)) (Finset.mem_univ (0 : E))
  rw [map_zero, Part2.signZ2_zero, hsum0, sum_erase_zero_eq_sum_Cset hω hg hgnc] at hsplit
  change 1 + ∑ k : ZMod 3, Kperiod tr g k = 0 at hsplit
  have h12 := Kperiod_one_eq_two tr htr_sq hg
  rw [zmod3_sum, ← h12] at hsplit; unfold Gval; exact ⟨by linarith, by linarith, by linarith⟩
noncomputable def theta0 (tr : E →+ ZMod 2) (c : E) : ℤ := ∑ y : E, Part2.signZ2 (tr (c * y ^ 3))
omit [CharP E 2] in lemma theta0_zero (tr : E →+ ZMod 2) : theta0 tr 0 = (Fintype.card E : ℤ) := by
  simp [theta0, Part2.signZ2_zero]
lemma sum_comp_cube_div_three {ω g c : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0)
    {k : ZMod 3} (hc : c ∈ Cset g k) (f : E → ℤ) :
    (∑ y ∈ (Finset.univ : Finset E).erase 0, f (c * y ^ 3)) = 3 * ∑ u ∈ Cset g k, f u := by
  have hc0 : c ≠ 0 := Cset_ne_zero hg hc
  have hmaps : ∀ y ∈ (Finset.univ : Finset E).erase 0, c * y ^ 3 ∈ Cset g k := fun y hy => by
    have hy3 : y ^ 3 ∈ Cset g 0 := by rw [Cset_zero]; exact mem_C0_iff.mpr ⟨y, (Finset.mem_erase.mp hy).1, rfl⟩
    simpa using Cset_mul_mem hg hc hy3
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have huc : u / c ∈ (C0 : Finset E) := by
    simpa [div_eq_mul_inv, Cset_zero] using Cset_mul_mem hg hu (Cset_inv_mem hg hc)
  have heq : ((Finset.univ : Finset E).erase 0).filter (fun y : E => c * y ^ 3 = u) =
      Finset.univ.filter (fun y : E => y ^ 3 = u / c) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun ⟨_, h⟩ => (eq_div_iff hc0).mpr (by rw [mul_comm]; exact h),
      fun h => ⟨fun h0 => C0_ne_zero huc (by rw [← h, h0]; ring), by rw [h, mul_div_cancel₀ _ hc0]⟩⟩
  rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
    Finset.sum_const, heq, card_cube_fiber_eq_three hω huc, nsmul_eq_mul]; norm_num
lemma theta0_of_mem_Cset (tr : E →+ ZMod 2) {ω g c : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0)
    {k : ZMod 3} (hc : c ∈ Cset g k) : theta0 tr c = 1 + 3 * Kperiod tr g k := by
  unfold theta0 Kperiod; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))]
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, map_zero, Part2.signZ2_zero]
  rw [sum_comp_cube_div_three hω hg hc (fun u => Part2.signZ2 (tr u))]

/-- Real cubic-sum Parseval: `∑_{c ∈ E} Θ(0, c)² = q(3q - 2)`. -/
theorem sum_theta0_sq (tr : E →+ ZMod 2) (htr_ne : ∃ z : E, tr z ≠ 0) {ω : E} (hω : ω ^ 2 + ω = 1) :
    (∑ c : E, theta0 tr c ^ 2) = (Fintype.card E : ℤ) * (3 * (Fintype.card E : ℤ) - 2) := by
  have hsq : ∀ c : E, theta0 tr c ^ 2 =
      ∑ x : E, ∑ y : E, Part2.signZ2 (tr ((x ^ 3 + y ^ 3) * c)) := fun c => by
    unfold theta0; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by
      rw [← Part2.signZ2_add, ← map_add, show c * x ^ 3 + c * y ^ 3 = (x ^ 3 + y ^ 3) * c by ring])
  simp_rw [hsq]; rw [Finset.sum_comm]; rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
  have hrow : ∀ x : E, (∑ y : E, ∑ c : E, Part2.signZ2 (tr ((x ^ 3 + y ^ 3) * c))) =
      (Fintype.card E : ℤ) * (if x = 0 then 1 else 3) := fun x => by
    have hin : ∀ y : E, (∑ c : E, Part2.signZ2 (tr ((x ^ 3 + y ^ 3) * c))) =
        if y ^ 3 = x ^ 3 then (Fintype.card E : ℤ) else 0 := fun y => by
      rw [Part2.sum_signZ2_mul tr htr_ne]
      by_cases hxy : y ^ 3 = x ^ 3
      · simp only [hxy, CharTwo.add_self_eq_zero, ↓reduceIte]
      · have hne : x ^ 3 + y ^ 3 ≠ 0 := fun h => hxy (eq_of_add_zero h).symm
        simp only [hne, hxy, ↓reduceIte]
    simp_rw [hin, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rw [mul_comm]; congr 1
    by_cases hx : x = 0
    · subst hx; simp only [↓reduceIte]
      have hset : Finset.univ.filter (fun y : E => y ^ 3 = (0 : E) ^ 3) = {0} := by ext y; simp
      rw [hset, Finset.card_singleton]; norm_num
    · simp only [hx, ↓reduceIte, card_cube_fiber_eq_three hω (mem_C0_iff.mpr ⟨x, hx, rfl⟩)]; norm_num
  simp_rw [hrow, ← Finset.mul_sum]; congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))]; simp only [↓reduceIte]
  have hcongr : (∑ x ∈ (Finset.univ : Finset E).erase 0, if x = 0 then (1 : ℤ) else 3) =
      ∑ _x ∈ (Finset.univ : Finset E).erase 0, (3 : ℤ) :=
    Finset.sum_congr rfl (fun x hx => by simp only [(Finset.mem_erase.mp hx).1, ↓reduceIte])
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card E), Nat.cast_one]; ring

/-- **Real Parseval proof of `G² = q`** (ZERO complex numbers, ZERO Dickson/Jacobi sums). -/
theorem Gval_sq_eq_card (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) {ω g : E} (hω : ω ^ 2 + ω = 1)
    (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) : Gval tr g ^ 2 = (Fintype.card E : ℤ) := by
  have hP := sum_theta0_sq tr htr_ne hω
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E)), theta0_zero,
    sum_erase_zero_eq_sum_Cset hω hg hgnc] at hP
  obtain ⟨hG0, hG1, hG2⟩ := three_Kperiod_eq_Gval tr htr_sq htr_ne hω hg hgnc
  have hcos : ∀ k : ZMod 3, (∑ c ∈ Cset g k, theta0 tr c ^ 2) =
      ((C0 : Finset E).card : ℤ) * (1 + 3 * Kperiod tr g k) ^ 2 := fun k => by
    rw [Finset.sum_congr rfl (fun c hc => by rw [theta0_of_mem_Cset tr hω hg hc]),
      Finset.sum_const, Cset_card hg k, nsmul_eq_mul]
  simp_rw [hcos] at hP; rw [zmod3_sum, hG0, hG1, hG2] at hP
  have hC0 : 3 * ((C0 : Finset E).card : ℤ) = (Fintype.card E : ℤ) - 1 := by
    have h3 := three_mul_card_C0 hω; have h1 : 1 ≤ Fintype.card E := Fintype.card_pos; omega
  have hq4 : 4 ≤ (Fintype.card E : ℤ) := by exact_mod_cast four_le_card_of_omega hω
  have hmul : 6 * ((Fintype.card E : ℤ) - 1) * Gval tr g ^ 2 =
      6 * ((Fintype.card E : ℤ) - 1) * (Fintype.card E : ℤ) := by
    linear_combination 3 * hP - 6 * Gval tr g ^ 2 * hC0
  exact mul_left_cancel₀ (by omega : 6 * ((Fintype.card E : ℤ) - 1) ≠ 0) hmul
lemma Kperiod_quad_sums (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) {ω g : E} (hω : ω ^ 2 + ω = 1)
    (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) :
    3 * (Kperiod tr g 0 ^ 2 + 2 * Kperiod tr g 1 ^ 2) = 2 * (Fintype.card E : ℤ) + 1 ∧
      3 * (2 * Kperiod tr g 0 * Kperiod tr g 1 + Kperiod tr g 1 ^ 2) = 1 - (Fintype.card E : ℤ) := by
  obtain ⟨hG0, hG1, _⟩ := three_Kperiod_eq_Gval tr htr_sq htr_ne hω hg hgnc
  have hG2 := Gval_sq_eq_card tr htr_sq htr_ne hω hg hgnc
  have h1 : 9 * (Kperiod tr g 0 ^ 2 + 2 * Kperiod tr g 1 ^ 2) = 6 * Gval tr g ^ 2 + 3 := by
    linear_combination (3 * Kperiod tr g 0 + 2 * Gval tr g - 1) * hG0 + 2 * (3 * Kperiod tr g 1 - Gval tr g - 1) * hG1
  have h2 : 9 * (2 * Kperiod tr g 0 * Kperiod tr g 1 + Kperiod tr g 1 ^ 2) = 3 - 3 * Gval tr g ^ 2 := by
    linear_combination 2 * (3 * Kperiod tr g 1) * hG0 + (3 * Gval tr g + 3 * Kperiod tr g 1 - 3) * hG1
  exact ⟨by linarith, by linarith⟩
noncomputable def Tcount (tr : E →+ ZMod 2) (g : E) (k : ZMod 3) : ℤ :=
  (((Cset g k).filter (fun x => tr x = 0)).card : ℤ)
omit [CharP E 2] in lemma two_Tcount_eq (tr : E →+ ZMod 2) {g : E} (hg : g ≠ 0) (k : ZMod 3) :
    2 * Tcount tr g k = ((C0 : Finset E).card : ℤ) + Kperiod tr g k := by
  unfold Tcount Kperiod
  have h1 : 2 * (((Cset g k).filter (fun x => tr x = 0)).card : ℤ) =
      ∑ x ∈ Cset g k, (1 + Part2.signZ2 (tr x)) := by
    have hpt : ∀ x : E, (1 + Part2.signZ2 (tr x)) = if tr x = 0 then (2 : ℤ) else 0 := fun x => by
      unfold Part2.signZ2; split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Cset_card hg k, nsmul_eq_mul, mul_one]
lemma six_Tcount_eq (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) {ω g : E} (hω : ω ^ 2 + ω = 1)
    (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) (k : ZMod 3) :
    6 * Tcount tr g k =
      if k = 0 then (Fintype.card E : ℤ) - 2 + 2 * Gval tr g
      else (Fintype.card E : ℤ) - 2 - Gval tr g := by
  have h2T := two_Tcount_eq tr hg k
  have hC0 : 3 * ((C0 : Finset E).card : ℤ) = (Fintype.card E : ℤ) - 1 := by
    have h3 := three_mul_card_C0 hω; have h1 : 1 ≤ Fintype.card E := Fintype.card_pos; omega
  obtain ⟨hG0, hG1, hG2⟩ := three_Kperiod_eq_Gval tr htr_sq htr_ne hω hg hgnc
  rcases zmod3_cases k with rfl | rfl | rfl
  · simp only [↓reduceIte]; linarith
  · simp only [zmod3_one_ne_zero, ↓reduceIte]; linarith
  · simp only [zmod3_two_ne_zero, ↓reduceIte]; linarith
omit [CharP E 2] in lemma card_Cset_tr_erase_one (tr : E →+ ZMod 2) (htr1 : tr 1 = 0)
    {g : E} (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) (k : ZMod 3) :
    ((((Cset g k).filter (fun a => tr a = 0)).erase 1).card : ℤ) =
      Tcount tr g k - if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]
    have h1m : (1 : E) ∈ (Cset g 0).filter (fun a => tr a = 0) :=
      Finset.mem_filter.mpr ⟨by rw [Cset_zero]; exact one_mem_C0, htr1⟩
    rw [Finset.card_erase_of_mem h1m, Nat.cast_sub (Finset.card_pos.mpr ⟨1, h1m⟩), Nat.cast_one]; rfl
  · simp only [hk, ↓reduceIte, sub_zero]
    have h1nm : (1 : E) ∉ (Cset g k).filter (fun a => tr a = 0) := fun h =>
      Finset.disjoint_left.mp (Cset_disjoint hg hgnc (Ne.symm hk))
        (by rw [Cset_zero]; exact one_mem_C0) (Finset.mem_filter.mp h).1
    rw [Finset.erase_eq_of_notMem h1nm]; rfl

end RealParsevalAndCosets

/-! ## §2. Root count `n(a)` and exact even-`f` line defect `6 (O_ξ − Z_ξ)` -/

section LineDefectEven

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical
noncomputable def nSet (a : E) : Finset E := Finset.univ.filter (fun Y : E => Y ^ 3 + Y = a)
noncomputable def nCnt (a : E) : ℤ := ((nSet a).card : ℤ)
omit [CharP E 2] in lemma mem_nSet {a Y : E} : Y ∈ nSet a ↔ Y ^ 3 + Y = a := by simp [nSet]
omit [Fintype E] in private lemma shifted_cubic_eq (b Y : E) :
    (b * (Y + 1)) ^ 3 + b * (b * (Y + 1)) ^ 2 = b ^ 3 * (Y ^ 3 + Y) := by
  have h2 : (2 : E) = 0 := char2_two
  linear_combination (b ^ 3 * (2 * Y ^ 2 + 2 * Y + 1)) * h2
lemma Nbc_eq_nCnt_div {b c : E} (hb : b ≠ 0) : Part18b1.Nbc b c = nCnt (c / b ^ 3) := by
  rw [Part18b1.Nbc_def, nCnt]; congr 1
  refine Finset.card_bij (fun (t : E) _ => t / b + 1) ?_ ?_ ?_
  · intro t ht; rw [Part18b1.mem_Nset] at ht; rw [mem_nSet]
    have hmul : b * (t / b + 1 + 1) = t := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, mul_div_cancel₀ _ hb]
    have hcub := shifted_cubic_eq b (t / b + 1); rw [hmul, ht] at hcub
    rw [eq_div_iff (pow_ne_zero 3 hb), mul_comm]; exact hcub.symm
  · intro t1 _ t2 _ h
    rw [← div_mul_cancel₀ t1 hb, add_right_cancel h, div_mul_cancel₀ t2 hb]
  · intro Y hY; rw [mem_nSet] at hY
    refine ⟨b * (Y + 1), ?_, by rw [mul_div_cancel_left₀ _ hb, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
    rw [Part18b1.mem_Nset, shifted_cubic_eq, hY, mul_div_cancel₀ _ (pow_ne_zero 3 hb)]
lemma nCnt_values {a : E} (ha : a ≠ 0) : nCnt a = 0 ∨ nCnt a = 1 ∨ nCnt a = 3 := by
  have h := Nbc_eq_nCnt_div (b := (1 : E)) (c := a) one_ne_zero
  simp only [one_pow, div_one] at h; rw [← h]; exact Part18b1.Nbc_values ha
lemma sum_comp_div_cube_eq_three {ω g ξ : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0)
    {k : ZMod 3} (hξ : ξ ∈ Cset g k) (f : E → ℤ) :
    (∑ b ∈ (Finset.univ : Finset E).erase 0, f (ξ / b ^ 3)) = 3 * ∑ a ∈ Cset g k, f a := by
  have hinv : (∑ b ∈ (Finset.univ : Finset E).erase 0, f (ξ / b ^ 3)) =
      ∑ y ∈ (Finset.univ : Finset E).erase 0, f (ξ * y ^ 3) :=
    Finset.sum_bij (fun b _ => b⁻¹)
      (fun b hb => Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hb).1, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => inv_injective h)
      (fun y hy => ⟨y⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩, inv_inv y⟩)
      (fun _ _ => by rw [div_eq_mul_inv, inv_pow])
  rw [hinv]; exact sum_comp_cube_div_three hω hg hξ f

/-- `∑_{a ∈ C_k} n(a) = |C₀| - [k = 0]` via the involution `Y ↦ Y / (Y + 1)`. -/
lemma sum_nCnt_Cset {g : E} (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) (k : ZMod 3) :
    (∑ a ∈ Cset g k, nCnt a) = ((C0 : Finset E).card : ℤ) - (if k = 0 then 1 else 0) := by
  have h2 : (2 : E) = 0 := char2_two
  simp_rw [nCnt]; rw [← Nat.cast_sum]
  set S := Finset.univ.filter (fun Y : E => Y ^ 3 + Y ∈ Cset g k)
  have hfib : (∑ a ∈ Cset g k, (nSet a).card) = S.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun Y : E => Y ^ 3 + Y) (s := S) (t := Cset g k)
      (fun Y hY => (Finset.mem_filter.mp hY).2)]
    refine Finset.sum_congr rfl (fun a ha => ?_); congr 1; ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nSet, S]
    exact ⟨fun hY => ⟨hY ▸ ha, hY⟩, fun hY => hY.2⟩
  have hbij : S.card = ((Cset g k).erase 1).card := by
    refine Finset.card_bij (fun (Y : E) _ => Y / (Y + 1)) ?_ ?_ ?_
    · intro Y hY
      have hmem : Y ^ 3 + Y ∈ Cset g k := (Finset.mem_filter.mp hY).2
      have hY1 : Y + 1 ≠ 0 := fun h1 => Cset_ne_zero hg hmem (by rw [eq_of_add_zero h1]; simp [CharTwo.add_self_eq_zero])
      have hne1 : Y / (Y + 1) ≠ 1 := fun h => one_ne_zero (add_eq_left.mp ((div_eq_one_iff_eq hY1).mp h).symm)
      have hcub : (Y + 1) ^ 3 ∈ Cset g 0 := by rw [Cset_zero]; exact mem_C0_iff.mpr ⟨Y + 1, hY1, rfl⟩
      have hprod : (Y ^ 3 + Y) * ((Y + 1) ^ 3)⁻¹ = Y / (Y + 1) := by field_simp [hY1]; linear_combination -(Y ^ 2) * h2
      exact Finset.mem_erase.mpr ⟨hne1, by simpa [hprod] using Cset_mul_mem hg hmem (Cset_inv_mem hg hcub)⟩
    · intro Y1 hY1 Y2 hY2 h
      have h1 : Y1 + 1 ≠ 0 := fun h0 => Cset_ne_zero hg (Finset.mem_filter.mp hY1).2
        (by rw [eq_of_add_zero h0]; simp [CharTwo.add_self_eq_zero])
      have h2' : Y2 + 1 ≠ 0 := fun h0 => Cset_ne_zero hg (Finset.mem_filter.mp hY2).2
        (by rw [eq_of_add_zero h0]; simp [CharTwo.add_self_eq_zero])
      have hmul : Y1 * (Y2 + 1) = Y2 * (Y1 + 1) := (div_eq_div_iff h1 h2').mp h
      exact eq_of_add_zero (by linear_combination hmul + Y2 * h2)
    · intro u hu
      obtain ⟨hu1, huk⟩ := Finset.mem_erase.mp hu
      have hu1' : u + 1 ≠ 0 := fun h0 => hu1 (eq_of_add_zero h0)
      refine ⟨u / (u + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : (u / (u + 1)) ^ 3 + u / (u + 1) = u * ((u + 1) ^ 3)⁻¹ := by
          field_simp [hu1']; linear_combination (u ^ 3 + u ^ 2) * h2
        rw [heq]
        have hcub : (u + 1) ^ 3 ∈ Cset g 0 := by rw [Cset_zero]; exact mem_C0_iff.mpr ⟨u + 1, hu1', rfl⟩
        simpa using Cset_mul_mem hg huk (Cset_inv_mem hg hcub)
      · have hden : u / (u + 1) + 1 = (u + 1)⁻¹ := by field_simp [hu1']; linear_combination u * h2
        rw [hden, div_inv_eq_mul, div_mul_cancel₀ _ hu1']
  rw [hfib, hbij]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]
    have h1m : (1 : E) ∈ Cset g 0 := by rw [Cset_zero]; exact one_mem_C0
    rw [Finset.card_erase_of_mem h1m, Cset_card hg 0,
      Nat.cast_sub (Finset.card_pos.mpr ⟨1, one_mem_C0⟩), Nat.cast_one]
  · simp only [hk, ↓reduceIte, sub_zero]
    have h1nm : (1 : E) ∉ Cset g k := fun h =>
      Finset.disjoint_left.mp (Cset_disjoint hg hgnc (Ne.symm hk))
        (by rw [Cset_zero]; exact one_mem_C0) h
    rw [Finset.erase_eq_of_notMem h1nm, Cset_card hg k]
omit [Fintype E] in private lemma pair_cube_diff_ident {Y Z : E} (hne : Y ≠ Z) (heq : Y ^ 3 + Y = Z ^ 3 + Z) :
    (Y / (Y + Z)) ^ 2 + Y / (Y + Z) = 1 + (1 / (Y + Z)) ^ 2 ∧ Y ^ 3 + Y = (Y + Z) ^ 3 + (Y + Z) := by
  have h2 : (2 : E) = 0 := char2_two
  set s := Y + Z
  have hs : s ≠ 0 := fun h0 => hne (eq_of_add_zero h0)
  have hZ : Z = Y + s := (add_cancel_l Y Z).symm
  have h0 : s * (Y ^ 2 + s * Y + s ^ 2 + 1) = 0 := by
    have hsum : (Y ^ 3 + Y) + (Z ^ 3 + Z) = 0 := by rw [heq, CharTwo.add_self_eq_zero]
    rw [hZ] at hsum; linear_combination hsum - (Y ^ 3 + s * Y ^ 2 + s ^ 2 * Y + Y) * h2
  have hq : Y ^ 2 + s * Y + s ^ 2 + 1 = 0 := (mul_eq_zero.mp h0).resolve_left hs
  refine ⟨?_, eq_of_add_zero (by linear_combination (Y + s) * hq - (s * Y ^ 2 + s ^ 2 * Y) * h2)⟩
  field_simp [hs]; linear_combination hq - (s ^ 2 + 1) * h2
lemma card_pair_nSet_fiber (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0) (s : E) :
    (Finset.univ.filter (fun p : E × E =>
      p.1 ≠ p.2 ∧ p.1 ^ 3 + p.1 = p.2 ^ 3 + p.2 ∧ p.1 + p.2 = s)).card =
      if s ≠ 0 ∧ tr (1 / s) = 0 then 2 else 0 := by
  have h2 : (2 : E) = 0 := char2_two
  by_cases hs0 : s = 0
  · subst hs0; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨Y, Z⟩ _ ⟨hne, _, hsum⟩; exact hne (eq_of_add_zero hsum)
  · have hbij : (Finset.univ.filter (fun p : E × E =>
        p.1 ≠ p.2 ∧ p.1 ^ 3 + p.1 = p.2 ^ 3 + p.2 ∧ p.1 + p.2 = s)).card =
        (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = 1 + (1 / s) ^ 2)).card := by
      refine Finset.card_bij (fun (p : E × E) _ => p.1 / s) ?_ ?_ ?_
      · intro ⟨Y, Z⟩ hp
        obtain ⟨_, hne, heq, hsum⟩ := Finset.mem_filter.mp hp
        have h1 := (pair_cube_diff_ident hne heq).1; rw [hsum] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro ⟨Y1, Z1⟩ h1 ⟨Y2, Z2⟩ h2' h
        have hY : Y1 = Y2 := by rw [← div_mul_cancel₀ Y1 hs0, h, div_mul_cancel₀ Y2 hs0]
        have hs1 : Y1 + Z1 = s := (Finset.mem_filter.mp h1).2.2.2
        have hs2 : Y2 + Z2 = s := (Finset.mem_filter.mp h2').2.2.2
        rw [hY] at hs1; exact Prod.ext hY (add_left_cancel (hs1.trans hs2.symm))
      · intro γ hγ
        have hγ' : γ ^ 2 + γ = 1 + (1 / s) ^ 2 := (Finset.mem_filter.mp hγ).2
        refine ⟨(s * γ, s * γ + s), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hs0 (add_eq_left.mp h.symm), ?_, add_cancel_l (s * γ) s⟩,
          mul_div_cancel_left₀ γ hs0⟩
        have hq' : (s * γ) ^ 2 + s * (s * γ) + s ^ 2 + 1 = 0 := by
          have hm := congrArg (s ^ 2 * ·) hγ'
          have h1s : s ^ 2 * (1 / s) ^ 2 = 1 := by field_simp [hs0]
          simp only [mul_add, mul_one, h1s] at hm
          linear_combination hm + (s ^ 2 + 1) * h2
        exact eq_of_add_zero (by linear_combination s * hq' +
          ((s * γ) ^ 3 + s * (s * γ) ^ 2 + s ^ 2 * (s * γ) + s * γ) * h2)
    rw [hbij, card_as_fiber tr htr_sq htr_ne]
    have htr_iff : tr (1 + (1 / s) ^ 2) = 0 ↔ s ≠ 0 ∧ tr (1 / s) = 0 := by
      rw [map_add, htr1, zero_add, htr_sq]; simp [hs0]
    simp only [htr_iff]
lemma sum_fall2Z_nCnt_Cset (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {g : E} (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) (k : ZMod 3) :
    (∑ a ∈ Cset g k, Part18b1.fall2Z (nCnt a)) =
      2 * (Tcount tr g k - (if k = 0 then 1 else 0)) := by
  have h2 : (2 : E) = 0 := char2_two
  have hfall : ∀ a : E, Part18b1.fall2Z (nCnt a) = (((nSet a).offDiag).card : ℤ) := fun a => by
    rw [nCnt]; unfold Part18b1.fall2Z; rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  simp_rw [hfall]; rw [← Nat.cast_sum]
  set P := Finset.univ.filter (fun p : E × E =>
    p.1 ≠ p.2 ∧ p.1 ^ 3 + p.1 = p.2 ^ 3 + p.2 ∧ p.1 ^ 3 + p.1 ∈ Cset g k)
  set A_k := Finset.univ.filter (fun s : E => s ≠ 0 ∧ tr (1 / s) = 0 ∧ s ^ 3 + s ∈ Cset g k)
  have hPcard : (∑ a ∈ Cset g k, ((nSet a).offDiag).card) = P.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : E × E => p.1 ^ 3 + p.1) (s := P)
      (t := Cset g k) (fun p hp => (Finset.mem_filter.mp hp).2.2.2)]
    refine Finset.sum_congr rfl (fun a ha => ?_); congr 1; ext ⟨Y, Z⟩
    simp only [Finset.mem_offDiag, mem_nSet, Finset.mem_filter, Finset.mem_univ, true_and, P]
    exact ⟨fun ⟨h1, h2', hne⟩ => ⟨⟨hne, h1.trans h2'.symm, h1 ▸ ha⟩, h1⟩,
      fun ⟨⟨hne, h12, _⟩, h1⟩ => ⟨h1, h12.symm.trans h1, hne⟩⟩
  have hPfib : P.card = 2 * A_k.card := by
    have hmaps : ∀ p ∈ P, p.1 + p.2 ∈ A_k := fun p hp => by
      obtain ⟨_, hne, heq, hmem⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2'⟩ := pair_cube_diff_ident hne heq
      have htr0 := Part2.tr_artin_schreier_zero tr htr_sq (p.1 / (p.1 + p.2))
      rw [h1, map_add, htr1, zero_add, htr_sq] at htr0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne (eq_of_add_zero h0), htr0, h2' ▸ hmem⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hcongr : ∀ s ∈ A_k, (P.filter (fun p : E × E => p.1 + p.2 = s)).card = 2 := fun s hs => by
      obtain ⟨_, hs0, htrs, hsk⟩ := Finset.mem_filter.mp hs
      have heq : P.filter (fun p : E × E => p.1 + p.2 = s) = Finset.univ.filter (fun p : E × E =>
          p.1 ≠ p.2 ∧ p.1 ^ 3 + p.1 = p.2 ^ 3 + p.2 ∧ p.1 + p.2 = s) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        exact ⟨fun ⟨⟨hne, h12, _⟩, hsum⟩ => ⟨hne, h12, hsum⟩,
          fun ⟨hne, h12, hsum⟩ => ⟨⟨hne, h12, by rw [(pair_cube_diff_ident hne h12).2, hsum]; exact hsk⟩, hsum⟩⟩
      rw [heq, card_pair_nSet_fiber tr htr_sq htr_ne htr1 s, ite_eq_left_iff.mpr (fun h => absurd ⟨hs0, htrs⟩ h)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hAbij : A_k.card = (((Cset g (2 * k)).filter (fun w => tr w = 0)).erase 1).card := by
    refine Finset.card_bij (fun (s : E) _ => 1 + 1 / s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨_, hs0, htrs, hsk⟩ := Finset.mem_filter.mp hs
      have hw1 : 1 + 1 / s ≠ 1 := fun h => div_ne_zero one_ne_zero hs0 (add_eq_left.mp h)
      have hsq : (1 + 1 / s) ^ 2 = (s ^ 3 + s) * (s⁻¹) ^ 3 := by field_simp [hs0]; linear_combination s * h2
      have hw2mem : (1 + 1 / s) ^ 2 ∈ Cset g k := by
        rw [hsq]
        have hs3 : (s⁻¹) ^ 3 ∈ Cset g 0 := by rw [Cset_zero]; exact mem_C0_iff.mpr ⟨s⁻¹, inv_ne_zero hs0, rfl⟩
        simpa using Cset_mul_mem hg hsk hs3
      have hwmem : 1 + 1 / s ∈ Cset g (2 * k) := by have h := Cset_rt2_mem hg hw2mem; rwa [rt2_sq] at h
      exact Finset.mem_erase.mpr ⟨hw1, Finset.mem_filter.mpr ⟨hwmem, by rw [map_add, htr1, htrs, zero_add]⟩⟩
    · intro s1 _ s2 _ h; exact inv_injective (by simpa [one_div] using add_left_cancel h)
    · intro w hw
      obtain ⟨hw1, hwf⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwc, htrw⟩ := Finset.mem_filter.mp hwf
      have hw1' : 1 + w ≠ 0 := fun h0 => hw1 (eq_of_add_zero h0).symm
      refine ⟨(1 + w)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero hw1',
        by rw [one_div, inv_inv, map_add, htr1, htrw, zero_add], ?_⟩,
        by rw [one_div, inv_inv, add_cancel_l]⟩
      have heq : ((1 + w)⁻¹) ^ 3 + (1 + w)⁻¹ = w ^ 2 * ((1 + w)⁻¹) ^ 3 := by
        field_simp [hw1']; linear_combination (1 + w) * h2
      rw [heq]
      have hw2 : w ^ 2 ∈ Cset g k := by have h := Cset_sq_mem hg hwc; rwa [zmod3_two_mul_two k] at h
      have hc0 : ((1 + w)⁻¹) ^ 3 ∈ Cset g 0 := by rw [Cset_zero]; exact mem_C0_iff.mpr ⟨(1 + w)⁻¹, inv_ne_zero hw1', rfl⟩
      simpa using Cset_mul_mem hg hw2 hc0
  rw [hPcard, hPfib, hAbij, Nat.cast_mul]; change (2 : ℤ) * _ = _; rw [card_Cset_tr_erase_one tr htr1 hg hgnc (2 * k)]
  have hT2k : Tcount tr g (2 * k) = Tcount tr g k := by
    have h1 := two_Tcount_eq tr hg (2 * k); have h2' := two_Tcount_eq tr hg k
    have h12 := Kperiod_one_eq_two tr htr_sq hg
    rcases zmod3_cases k with rfl | rfl | rfl <;>
      simp only [mul_zero, mul_one, zmod3_two_mul_two_eq_one] at h1 ⊢ <;> linarith
  have hk2 : (2 * k = 0) ↔ (k = 0) := by
    rcases zmod3_cases k with rfl | rfl | rfl
    · simp
    · simp [zmod3_two_ne_zero]
    · simp [zmod3_two_mul_two_eq_one, zmod3_two_ne_zero]
  rw [hT2k]; simp only [hk2]

/-- **Exact even-`f` line defect `6 (O_ξ - Z_ξ)`.** -/
theorem six_lineDefect_even (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {ω g ξ : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E))
    {k : ZMod 3} (hξ : ξ ∈ Cset g k) :
    6 * Part18b1.lineDefect Part18b1.Nbc ξ =
      if k = 0 then (Fintype.card E : ℤ) - 2 - 10 * Gval tr g
      else (Fintype.card E : ℤ) + 4 + 5 * Gval tr g := by
  have hld : Part18b1.lineDefect Part18b1.Nbc ξ =
      3 * ∑ a ∈ Cset g k, ((if nCnt a = 1 then (1 : ℤ) else 0) - (if nCnt a = 0 then 1 else 0)) := by
    unfold Part18b1.lineDefect; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))]
    simp only [↓reduceIte, zero_add]
    have hcongr : (∑ b ∈ (Finset.univ : Finset E).erase 0,
        (if b = 0 then (0 : ℤ) else (if Part18b1.Nbc b ξ = 1 then 1 else 0) -
          (if Part18b1.Nbc b ξ = 0 then 1 else 0))) =
        ∑ b ∈ (Finset.univ : Finset E).erase 0, ((if nCnt (ξ / b ^ 3) = 1 then (1 : ℤ) else 0) -
            (if nCnt (ξ / b ^ 3) = 0 then 1 else 0)) :=
      Finset.sum_congr rfl (fun b hb => by
        have hb0 := (Finset.mem_erase.mp hb).1; simp only [hb0, ↓reduceIte, Nbc_eq_nCnt_div hb0])
    rw [hcongr]; exact sum_comp_div_cube_eq_three hω hg hξ
      (fun a => (if nCnt a = 1 then (1 : ℤ) else 0) - (if nCnt a = 0 then 1 else 0))
  have hpoly : ∀ a ∈ Cset g k, 6 * ((if nCnt a = 1 then (1 : ℤ) else 0) - (if nCnt a = 0 then 1 else 0)) =
        -6 + 12 * nCnt a - 5 * Part18b1.fall2Z (nCnt a) := fun a ha => by
    unfold Part18b1.fall2Z; rcases nCnt_values (Cset_ne_zero hg ha) with h | h | h <;> rw [h] <;> decide
  have h2ld : 2 * Part18b1.lineDefect Part18b1.Nbc ξ =
      ∑ a ∈ Cset g k, (-6 + 12 * nCnt a - 5 * Part18b1.fall2Z (nCnt a)) := by
    rw [hld, ← mul_assoc, show (2 : ℤ) * 3 = 6 by norm_num, Finset.mul_sum]; exact Finset.sum_congr rfl hpoly
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Cset_card hg k, nsmul_eq_mul] at h2ld
  rw [sum_nCnt_Cset hg hgnc k, sum_fall2Z_nCnt_Cset tr htr_sq htr_ne htr1 hg hgnc k] at h2ld
  have hC0 : 3 * ((C0 : Finset E).card : ℤ) = (Fintype.card E : ℤ) - 1 := by
    have h3 := three_mul_card_C0 hω; have h1 : 1 ≤ Fintype.card E := Fintype.card_pos; omega
  have h6T := six_Tcount_eq tr htr_sq htr_ne hω hg hgnc k
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] at h2ld h6T ⊢ <;> linarith

end LineDefectEven

/-! ## §3. Exact `b = 0` cyclotomic row `36 cyc_κ` and `b ≠ 0` reduction `12 M_κ` -/

section S22Decomposition

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical
noncomputable def cycCount (ξ : E) : ℤ := (((C0 : Finset E).filter (fun c => c + ξ ∈ (C0 : Finset E))).card : ℤ)
lemma sum_fall2Z_b_zero {ω : E} (hω : ω ^ 2 + ω = 1) (ξ : E) : (∑ c : E, Part18b1.fall2Z (Part18b1.Nbc 0 c) *
      Part18b1.fall2Z (Part18b1.Nbc 0 (c + ξ))) = 36 * cycCount ξ := by
  have hN0 : ∀ c : E, Part18b1.fall2Z (Part18b1.Nbc 0 c) =
      if c ∈ (C0 : Finset E) then 6 else 0 := fun c => by
    rw [Part18b1.Nbc_def]
    have hset : Part18b1.Nset (0 : E) c = Finset.univ.filter (fun y : E => y ^ 3 = c) := by
      ext y; simp [Part18b1.mem_Nset]
    rw [hset]
    by_cases hc : c ∈ (C0 : Finset E)
    · simp only [hc, ↓reduceIte, card_cube_fiber_eq_three hω hc]; decide
    · simp only [hc, ↓reduceIte]
      by_cases hc0 : c = 0
      · subst hc0
        have h0 : Finset.univ.filter (fun y : E => y ^ 3 = (0 : E)) = {0} := by ext y; simp
        rw [h0, Finset.card_singleton]; decide
      · have hemp : Finset.univ.filter (fun y : E => y ^ 3 = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y _ hy; exact hc (mem_C0_iff.mpr ⟨y, fun h0 => hc0 (by rw [← hy, h0]; ring), hy⟩)
        rw [hemp, Finset.card_empty]; decide
  simp_rw [hN0]
  have hpt : ∀ c : E, (if c ∈ (C0 : Finset E) then (6 : ℤ) else 0) *
      (if c + ξ ∈ (C0 : Finset E) then 6 else 0) =
      if c ∈ (C0 : Finset E) ∧ c + ξ ∈ (C0 : Finset E) then 36 else 0 := fun c => by
    by_cases h1 : c ∈ (C0 : Finset E) <;> by_cases h2 : c + ξ ∈ (C0 : Finset E) <;> simp [h1, h2]
  have hfilt : Finset.univ.filter (fun c : E => c ∈ (C0 : Finset E) ∧ c + ξ ∈ (C0 : Finset E)) =
      (C0 : Finset E).filter (fun c => c + ξ ∈ (C0 : Finset E)) := by ext c; simp
  simp_rw [hpt, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, cycCount, mul_comm]

/-- Elementary real `y³ + z³ = ξ` count: `9 · cyc(ξ) = 6 T_κ - 6 [κ = 0]`. -/
lemma nine_cycCount_eq (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {ω g ξ : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E))
    {k : ZMod 3} (hξ : ξ ∈ Cset g k) :
    9 * cycCount ξ = 6 * Tcount tr g k - (if k = 0 then 6 else 0) := by
  have h2 : (2 : E) = 0 := char2_two
  have hξ0 : ξ ≠ 0 := Cset_ne_zero hg hξ
  set Nset3 := Finset.univ.filter (fun p : E × E => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ^ 3 + p.2 ^ 3 = ξ)
  have h9 : (Nset3.card : ℤ) = 9 * cycCount ξ := by
    unfold cycCount; rw [← Nat.cast_ofNat (n := 9), ← Nat.cast_mul]; congr 1
    set Cξ := (C0 : Finset E).filter (fun c => c + ξ ∈ (C0 : Finset E))
    have hmaps : ∀ p ∈ Nset3, p.1 ^ 3 ∈ Cξ := fun p hp => by
      obtain ⟨_, hp1, hp2, hsum⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨mem_C0_iff.mpr ⟨p.1, hp1, rfl⟩, ?_⟩
      rw [← hsum, add_cancel_l]; exact mem_C0_iff.mpr ⟨p.2, hp2, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ c ∈ Cξ, (Nset3.filter (fun p : E × E => p.1 ^ 3 = c)).card = 9 := fun c hc => by
      obtain ⟨hc0, hcξ⟩ := Finset.mem_filter.mp hc
      have heq : Nset3.filter (fun p : E × E => p.1 ^ 3 = c) =
          (Finset.univ.filter (fun y : E => y ^ 3 = c)) ×ˢ
            (Finset.univ.filter (fun z : E => z ^ 3 = c + ξ)) := by
        ext ⟨y, z⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Nset3]
        refine ⟨fun ⟨⟨_, _, hsum⟩, hy⟩ => ⟨hy, by rw [← hsum, ← hy, add_cancel_l]⟩,
          fun ⟨hy, hz⟩ => ⟨⟨fun h => C0_ne_zero hc0 (by rw [← hy, h]; ring),
            fun h => C0_ne_zero hcξ (by rw [← hz, h]; ring),
            by rw [hy, hz, add_cancel_l]⟩, hy⟩⟩
      rw [heq, Finset.card_product, card_cube_fiber_eq_three hω hc0, card_cube_fiber_eq_three hω hcξ]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← h9]
  have hfibu : (Nset3.card : ℤ) =
      ∑ u ∈ (Finset.univ : Finset E).erase 0, if tr (ξ / u ^ 3) = 0 ∧ ξ / u ^ 3 ≠ 1 then (2 : ℤ) else 0 := by
    have hmaps : ∀ p ∈ Nset3, p.1 + p.2 ∈ (Finset.univ : Finset E).erase 0 := fun p hp => by
      obtain ⟨_, _, _, hsum⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨fun h0 => hξ0 (by rw [← hsum, eq_of_add_zero h0, CharTwo.add_self_eq_zero]),
        Finset.mem_univ _⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hbij : (Nset3.filter (fun p : E × E => p.1 + p.2 = u)).card =
        if ξ / u ^ 3 = 1 then 0 else (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = 1 + ξ / u ^ 3)).card := by
      have hcub : ∀ y : E, y ^ 3 + (y + u) ^ 3 = u ^ 3 * ((y / u) ^ 2 + y / u + 1) := fun y => by
        field_simp [hu0]; linear_combination (y ^ 3 + u * y ^ 2 + u ^ 2 * y) * h2
      by_cases hu1 : ξ / u ^ 3 = 1
      · simp only [hu1, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨y, z⟩ hm huy
        obtain ⟨_, hy0, hz0, hsum⟩ := Finset.mem_filter.mp hm
        have hz : z = y + u := by rw [← huy, add_cancel_l]
        dsimp only at hsum; rw [hz, hcub] at hsum
        have h1 : (y / u) ^ 2 + y / u + 1 = ξ / u ^ 3 :=
          (eq_div_iff (pow_ne_zero 3 hu0)).mpr (by rw [mul_comm]; exact hsum)
        rw [hu1] at h1
        have hfac : (y / u) * (y / u + 1) = 0 := by linear_combination add_eq_right.mp h1
        rcases mul_eq_zero.mp hfac with ha | hb
        · exact hy0 (by rw [← div_mul_cancel₀ y hu0, ha, zero_mul])
        · exact hz0 (by rw [hz, ← div_mul_cancel₀ y hu0, eq_of_add_zero hb, one_mul, CharTwo.add_self_eq_zero])
      · simp only [hu1, ↓reduceIte]
        refine Finset.card_bij (fun (p : E × E) _ => p.1 / u) ?_ ?_ ?_
        · intro ⟨y, z⟩ hp
          obtain ⟨hm, huy⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, _, _, hsum⟩ := Finset.mem_filter.mp hm
          have hz : z = y + u := by rw [← huy, add_cancel_l]
          dsimp only at hsum; rw [hz, hcub] at hsum
          have h1 : (y / u) ^ 2 + y / u + 1 = ξ / u ^ 3 :=
            (eq_div_iff (pow_ne_zero 3 hu0)).mpr (by rw [mul_comm]; exact hsum)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_eq_iff.mp h1⟩
        · intro ⟨y1, z1⟩ h1 ⟨y2, z2⟩ h2' h
          have hy : y1 = y2 := by rw [← div_mul_cancel₀ y1 hu0, h, div_mul_cancel₀ y2 hu0]
          have hs1 : y1 + z1 = u := (Finset.mem_filter.mp h1).2
          have hs2 : y2 + z2 = u := (Finset.mem_filter.mp h2').2
          rw [hy] at hs1; exact Prod.ext hy (add_left_cancel (hs1.trans hs2.symm))
        · intro γ hγ
          have hγ' : γ ^ 2 + γ = 1 + ξ / u ^ 3 := (Finset.mem_filter.mp hγ).2
          have hγ0 : γ ≠ 0 := fun h => hu1 (eq_of_add_zero (by rw [h] at hγ'; linear_combination -hγ')).symm
          have hγ1 : γ ≠ 1 := fun h => hu1 (eq_of_add_zero (by rw [h] at hγ'; linear_combination -hγ' + h2)).symm
          have hne' : u * γ + u ≠ 0 := fun h => hγ1 (eq_of_add_zero ((mul_eq_zero.mp (by linear_combination h)).resolve_left hu0))
          refine ⟨(u * γ, u * γ + u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mul_ne_zero hu0 hγ0, hne', ?_⟩, add_cancel_l (u * γ) u⟩, mul_div_cancel_left₀ γ hu0⟩
          rw [hcub, mul_div_cancel_left₀ γ hu0, add_eq_iff.mpr hγ', mul_div_cancel₀ _ (pow_ne_zero 3 hu0)]
    rw [hbij, card_as_fiber tr htr_sq htr_ne, map_add, htr1, zero_add]
    by_cases h1 : ξ / u ^ 3 = 1 <;> by_cases htr : tr (ξ / u ^ 3) = 0 <;> simp [h1, htr]
  rw [hfibu, sum_comp_div_cube_eq_three hω hg hξ (fun a => if tr a = 0 ∧ a ≠ 1 then (2 : ℤ) else 0)]
  have hfilt : (Cset g k).filter (fun a => tr a = 0 ∧ a ≠ 1) =
      ((Cset g k).filter (fun a => tr a = 0)).erase 1 := by ext a; simp [and_comm, and_left_comm]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm, card_Cset_tr_erase_one tr htr1 hg hgnc k]
  split_ifs <;> ring
noncomputable def Mcount (tr : E →+ ZMod 2) (g : E) (k : ZMod 3) : ℤ := ((Finset.univ.filter (fun pq : E × E =>
    pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 ≠ pq.2 ∧ tr pq.1 = 0 ∧ tr pq.2 = 0 ∧
      1 + pq.1 * pq.2 * (pq.1 * pq.2 + 1) / (pq.1 + pq.2) ^ 2 ∈ Cset g k)).card : ℤ)
omit [Fintype E] in private lemma beta_sum_eq_cube_mul_lambda {p q' : E} (hp : p ≠ 0) (hq' : q' ≠ 0) (hpq : p ≠ q') :
    ((p⁻¹) ^ 3 + p⁻¹) + ((q'⁻¹) ^ 3 + q'⁻¹) =
      ((p + q') / (p * q')) ^ 3 * (1 + p * q' * (p * q' + 1) / (p + q') ^ 2) := by
  have h2 : (2 : E) = 0 := char2_two
  have hs : p + q' ≠ 0 := fun h0 => hpq (eq_of_add_zero h0)
  field_simp [hp, hq', hs]
  linear_combination -(2 * (p ^ 2 * q' + p * q' ^ 2)) * h2
private lemma card_Q_eq_four_PQ (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0) {g : E} (hg : g ≠ 0) (k : ZMod 3) :
    ((Finset.univ.filter (fun q : (E × E) × (E × E) =>
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ q.1.1 ^ 3 + q.1.1 = q.1.2 ^ 3 + q.1.2 ∧ q.2.1 ^ 3 + q.2.1 = q.2.2 ^ 3 + q.2.2 ∧
        (q.1.1 ^ 3 + q.1.1) + (q.2.1 ^ 3 + q.2.1) ∈ Cset g k)).card : ℤ) = 4 * Mcount tr g k := by
  set Q := Finset.univ.filter (fun q : (E × E) × (E × E) =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ q.1.1 ^ 3 + q.1.1 = q.1.2 ^ 3 + q.1.2 ∧ q.2.1 ^ 3 + q.2.1 = q.2.2 ^ 3 + q.2.2 ∧
      (q.1.1 ^ 3 + q.1.1) + (q.2.1 ^ 3 + q.2.1) ∈ Cset g k)
  set PQ := Finset.univ.filter (fun pq : E × E =>
    pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 ≠ pq.2 ∧ tr pq.1 = 0 ∧ tr pq.2 = 0 ∧
      1 + pq.1 * pq.2 * (pq.1 * pq.2 + 1) / (pq.1 + pq.2) ^ 2 ∈ Cset g k)
  change (Q.card : ℤ) = 4 * (PQ.card : ℤ)
  rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul]; congr 1
  have hmaps : ∀ q ∈ Q, ((q.1.1 + q.1.2)⁻¹, (q.2.1 + q.2.2)⁻¹) ∈ PQ := fun q hq => by
    obtain ⟨_, hne1, hne2, h12, h34, hmem⟩ := Finset.mem_filter.mp hq
    obtain ⟨hA1, hB1⟩ := pair_cube_diff_ident hne1 h12; obtain ⟨hA2, hB2⟩ := pair_cube_diff_ident hne2 h34
    set s1 := q.1.1 + q.1.2; set s2 := q.2.1 + q.2.2
    have hs1 : s1 ≠ 0 := fun h0 => hne1 (eq_of_add_zero h0)
    have hs2 : s2 ≠ 0 := fun h0 => hne2 (eq_of_add_zero h0)
    have htr1' := Part2.tr_artin_schreier_zero tr htr_sq (q.1.1 / s1)
    rw [hA1, map_add, htr1, zero_add, htr_sq, one_div] at htr1'
    have htr2' := Part2.tr_artin_schreier_zero tr htr_sq (q.2.1 / s2)
    rw [hA2, map_add, htr1, zero_add, htr_sq, one_div] at htr2'; rw [hB1, hB2] at hmem
    have hs12 : s1⁻¹ ≠ s2⁻¹ := fun heq => Cset_ne_zero hg hmem (by rw [inv_injective heq, CharTwo.add_self_eq_zero])
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero hs1, inv_ne_zero hs2, hs12, htr1', htr2', ?_⟩
    have hrel := beta_sum_eq_cube_mul_lambda (inv_ne_zero hs1) (inv_ne_zero hs2) hs12
    simp only [inv_inv] at hrel; rw [hrel] at hmem
    have hnz : (s1⁻¹ + s2⁻¹) / (s1⁻¹ * s2⁻¹) ≠ 0 :=
      div_ne_zero (fun h0 => hs12 (eq_of_add_zero h0)) (mul_ne_zero (inv_ne_zero hs1) (inv_ne_zero hs2))
    have hc0 : ((s1⁻¹ + s2⁻¹) / (s1⁻¹ * s2⁻¹)) ^ 3 ∈ Cset g 0 := by rw [Cset_zero]; exact mem_C0_iff.mpr ⟨_, hnz, rfl⟩
    have hm := Cset_mul_mem hg hmem (Cset_inv_mem hg hc0)
    rw [mul_comm (((s1⁻¹ + s2⁻¹) / (s1⁻¹ * s2⁻¹)) ^ 3), mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hnz), mul_one] at hm
    simpa using hm
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ pq ∈ PQ,
      (Q.filter (fun q : (E × E) × (E × E) => ((q.1.1 + q.1.2)⁻¹, (q.2.1 + q.2.2)⁻¹) = pq)).card = 4 := by
    intro ⟨p, q'⟩ hpq
    obtain ⟨_, hp0, hq0, hpq', htrp, htrq, hlam_mem⟩ := Finset.mem_filter.mp hpq
    have hsum_mem : ((p⁻¹) ^ 3 + p⁻¹) + ((q'⁻¹) ^ 3 + q'⁻¹) ∈ Cset g k := by
      rw [beta_sum_eq_cube_mul_lambda hp0 hq0 hpq']
      have hc0 : ((p + q') / (p * q')) ^ 3 ∈ Cset g 0 := by
        rw [Cset_zero]; exact mem_C0_iff.mpr ⟨_, div_ne_zero (fun h0 => hpq' (eq_of_add_zero h0))
          (mul_ne_zero hp0 hq0), rfl⟩
      simpa using Cset_mul_mem hg hc0 hlam_mem
    have heq : Q.filter (fun q : (E × E) × (E × E) =>
        ((q.1.1 + q.1.2)⁻¹, (q.2.1 + q.2.2)⁻¹) = (p, q')) =
        (Finset.univ.filter (fun a : E × E => a.1 ≠ a.2 ∧ a.1 ^ 3 + a.1 = a.2 ^ 3 + a.2 ∧ a.1 + a.2 = p⁻¹)) ×ˢ
        (Finset.univ.filter (fun b : E × E => b.1 ≠ b.2 ∧ b.1 ^ 3 + b.1 = b.2 ^ 3 + b.2 ∧ b.1 + b.2 = q'⁻¹)) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.mk.injEq, Q]
      exact ⟨fun ⟨⟨hne1, hne2, h12, h34, _⟩, hpa, hqb⟩ =>
          ⟨⟨hne1, h12, by rw [← hpa, inv_inv]⟩, ⟨hne2, h34, by rw [← hqb, inv_inv]⟩⟩,
        fun ⟨⟨hne1, h12, ha⟩, ⟨hne2, h34, hb⟩⟩ =>
          ⟨⟨hne1, hne2, h12, h34, by
            rw [(pair_cube_diff_ident hne1 h12).2, (pair_cube_diff_ident hne2 h34).2, ha, hb]; exact hsum_mem⟩,
           by rw [ha, inv_inv], by rw [hb, inv_inv]⟩⟩
    rw [heq, Finset.card_product, card_pair_nSet_fiber tr htr_sq htr_ne htr1 p⁻¹,
      card_pair_nSet_fiber tr htr_sq htr_ne htr1 q'⁻¹]
    have hp' : p⁻¹ ≠ 0 ∧ tr (1 / p⁻¹) = 0 := ⟨inv_ne_zero hp0, by simpa [one_div] using htrp⟩
    have hq' : q'⁻¹ ≠ 0 ∧ tr (1 / q'⁻¹) = 0 := ⟨inv_ne_zero hq0, by simpa [one_div] using htrq⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hp' h), ite_eq_left_iff.mpr (fun h => absurd hq' h)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
lemma sum_fall2Z_b_nz (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {ω g ξ : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0) {k : ZMod 3} (hξ : ξ ∈ Cset g k) :
    (∑ b ∈ (Finset.univ : Finset E).erase 0,
      ∑ c : E, Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      12 * Mcount tr g k := by
  have hcongr : ∀ b ∈ (Finset.univ : Finset E).erase 0,
      (∑ c : E, Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      ∑ a : E, Part18b1.fall2Z (nCnt a) * Part18b1.fall2Z (nCnt (a + ξ / b ^ 3)) := fun b hb => by
    have hb0 := (Finset.mem_erase.mp hb).1
    simp_rw [Nbc_eq_nCnt_div hb0, add_div]
    exact Fintype.sum_equiv (Equiv.divRight₀ (b ^ 3) (pow_ne_zero 3 hb0)) _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl hcongr, sum_comp_div_cube_eq_three hω hg hξ
    (fun w => ∑ a : E, Part18b1.fall2Z (nCnt a) * Part18b1.fall2Z (nCnt (a + w)))]
  have hfall : ∀ a : E, Part18b1.fall2Z (nCnt a) = (((nSet a).offDiag).card : ℤ) := fun a => by
    rw [nCnt]; unfold Part18b1.fall2Z; rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  set Q := Finset.univ.filter (fun q : (E × E) × (E × E) =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ q.1.1 ^ 3 + q.1.1 = q.1.2 ^ 3 + q.1.2 ∧ q.2.1 ^ 3 + q.2.1 = q.2.2 ^ 3 + q.2.2 ∧
      (q.1.1 ^ 3 + q.1.1) + (q.2.1 ^ 3 + q.2.1) ∈ Cset g k)
  have hQeq : (∑ w ∈ Cset g k, ∑ a : E, Part18b1.fall2Z (nCnt a) * Part18b1.fall2Z (nCnt (a + w))) =
      (Q.card : ℤ) := by
    simp_rw [hfall]
    have hnat : (∑ w ∈ Cset g k, ∑ a : E, ((nSet a).offDiag).card * ((nSet (a + w)).offDiag).card) = Q.card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun q : (E × E) × (E × E) => ((q.1.1 ^ 3 + q.1.1) + (q.2.1 ^ 3 + q.2.1), q.1.1 ^ 3 + q.1.1))
        (s := Q) (t := Cset g k ×ˢ (Finset.univ : Finset E))
        (fun q hq => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq).2.2.2.2.2, Finset.mem_univ _⟩),
        Finset.sum_product]
      refine Finset.sum_congr rfl (fun w hw => Finset.sum_congr rfl (fun a _ => ?_))
      rw [← Finset.card_product]; congr 1; ext ⟨⟨y1, z1⟩, ⟨y2, z2⟩⟩
      simp only [Finset.mem_product, Finset.mem_offDiag, mem_nSet, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq, Q]
      exact ⟨fun ⟨⟨h1, h2', hne1⟩, ⟨h3, h4, hne2⟩⟩ =>
          ⟨⟨hne1, hne2, h1.trans h2'.symm, h3.trans h4.symm, by rw [h1, h3, add_cancel_l]; exact hw⟩,
           by rw [h1, h3, add_cancel_l], h1⟩,
        fun ⟨⟨hne1, hne2, h12, h34, _⟩, hsum, h1⟩ =>
          ⟨⟨h1, h12.symm.trans h1, hne1⟩,
           ⟨by rw [← hsum, ← h1, add_cancel_l], h34.symm.trans (by rw [← hsum, ← h1, add_cancel_l]), hne2⟩⟩⟩
    rw [← hnat]; push_cast; rfl
  rw [hQeq, card_Q_eq_four_PQ tr htr_sq htr_ne htr1 hg k]; ring

end S22Decomposition

/-! ## §4. Complete 100% real integer evaluation of `12 M_κ` (Wave 108-C proof) -/

section RealMkappaEvaluation

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical
noncomputable def Ydom : Finset E := ((Finset.univ : Finset E).erase 0).erase 1
omit [CharP E 2] in lemma mem_Ydom {y : E} : y ∈ (Ydom : Finset E) ↔ y ≠ 0 ∧ y ≠ 1 := by simp [Ydom, and_comm]
omit [CharP E 2] in lemma card_Ydom : (Ydom : Finset E).card = Fintype.card E - 2 := by
  unfold Ydom; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega

/-- Pointwise Frobenius trace collapse on `(λ, y)`. -/
lemma trace_collapse_yz (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr1 : tr 1 = 0) {lam y : E} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    let c := (Part2.frobEquiv E).symm lam
    let z := (Part2.frobEquiv E).symm (lam + 1 + y ^ 2 + y)
    tr (z / y) = tr (c / y) ∧ tr (z / (y + 1)) = tr (c / (y + 1)) ∧
      tr (c / y) + tr (c / (y + 1)) = tr (c / (y ^ 2 + y)) := by
  intro c z
  have h2 : (2 : E) = 0 := char2_two
  have hy1' : y + 1 ≠ 0 := fun h0 => hy1 (eq_of_add_zero h0)
  have hc2 : c ^ 2 = lam := Part2.frobEquiv_symm_sq lam
  have hz2 : z ^ 2 = lam + 1 + y ^ 2 + y := Part2.frobEquiv_symm_sq _
  have hzy : tr (z / y) = tr (c / y) := by
    rw [← htr_sq (z / y), ← htr_sq (c / y), div_pow, div_pow, hz2, hc2]
    have halg : (lam + 1 + y ^ 2 + y) / y ^ 2 = lam / y ^ 2 + ((1 / y) ^ 2 + 1 / y) + 1 := by field_simp [hy0]; ring
    rw [halg, map_add, map_add, Part2.tr_artin_schreier_zero tr htr_sq (1 / y), htr1, add_zero, add_zero]
  have hzy1 : tr (z / (y + 1)) = tr (c / (y + 1)) := by
    rw [← htr_sq (z / (y + 1)), ← htr_sq (c / (y + 1)), div_pow, div_pow, hz2, hc2]
    have halg : (lam + 1 + y ^ 2 + y) / (y + 1) ^ 2 =
        lam / (y + 1) ^ 2 + ((1 / (y + 1)) ^ 2 + 1 / (y + 1)) + 1 := by
      field_simp [hy1']; linear_combination -(1 + y) * h2
    rw [halg, map_add, map_add, Part2.tr_artin_schreier_zero tr htr_sq (1 / (y + 1)), htr1, add_zero, add_zero]
  have hsum : tr (c / y) + tr (c / (y + 1)) = tr (c / (y ^ 2 + y)) := by
    rw [← map_add]; congr 1
    have hyy : y ^ 2 + y ≠ 0 := by rw [show y ^ 2 + y = y * (y + 1) by ring]; exact mul_ne_zero hy0 hy1'
    field_simp [hy0, hy1', hyy]; linear_combination (c * y) * h2
  exact ⟨hzy, hzy1, hsum⟩

/-- Explicit `(p, q') ↔ (λ, y)` bijection for `M_k`. -/
private lemma card_PQ_eq_card_LY (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr1 : tr 1 = 0) (g : E) (k : ZMod 3) :
    Mcount tr g k =
      (((Cset g k ×ˢ (Ydom : Finset E)).filter (fun ly : E × E =>
        ly.1 + 1 + ly.2 ^ 2 + ly.2 ≠ 0 ∧ tr ((Part2.frobEquiv E).symm ly.1 / ly.2) = 0 ∧
          tr ((Part2.frobEquiv E).symm ly.1 / (ly.2 + 1)) = 0)).card : ℤ) := by
  have h2 : (2 : E) = 0 := char2_two
  have hsq : ∀ p q' : E, p + q' ≠ 0 → (p * q' / (p + q')) ^ 2 =
        (1 + p * q' * (p * q' + 1) / (p + q') ^ 2) + 1 + (q' / (p + q')) ^ 2 + q' / (p + q') := by
    intro p q' hs; field_simp [hs]; linear_combination -((p + q') ^ 2 + q' ^ 2 + p * q') * h2
  have hy1_eq : ∀ p q' : E, p + q' ≠ 0 → q' / (p + q') + 1 = p / (p + q') := fun p q' hs => by
    field_simp [hs]; linear_combination q' * h2
  unfold Mcount; congr 1
  refine Finset.card_bij
    (fun (pq : E × E) _ => (1 + pq.1 * pq.2 * (pq.1 * pq.2 + 1) / (pq.1 + pq.2) ^ 2, pq.2 / (pq.1 + pq.2))) ?_ ?_ ?_
  · intro ⟨p, q'⟩ hpq
    obtain ⟨_, hp0, hq0, hpq', htrp, htrq, hlam⟩ := Finset.mem_filter.mp hpq
    have hs : p + q' ≠ 0 := fun h0 => hpq' (eq_of_add_zero h0)
    set y := q' / (p + q'); set z := p * q' / (p + q')
    set lam := 1 + p * q' * (p * q' + 1) / (p + q') ^ 2
    have hy0 : y ≠ 0 := div_ne_zero hq0 hs
    have hy1 : y ≠ 1 := fun h => hp0 (add_eq_right.mp ((div_eq_one_iff_eq hs).mp h).symm)
    have hz2 : z ^ 2 = lam + 1 + y ^ 2 + y := hsq p q' hs
    have hz_eq : (Part2.frobEquiv E).symm (lam + 1 + y ^ 2 + y) = z := by rw [← hz2, rt2_sq]
    have hzy : z / y = p := by dsimp only [y, z]; field_simp [hp0, hq0, hs]
    have hzy1 : z / (y + 1) = q' := by rw [hy1_eq p q' hs]; dsimp only [z]; field_simp [hp0, hq0, hs]
    obtain ⟨ht1, ht2, _⟩ := trace_collapse_yz tr htr_sq htr1 hy0 hy1 (lam := lam)
    rw [hz_eq, hzy] at ht1; rw [hz_eq, hzy1] at ht2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlam, mem_Ydom.mpr ⟨hy0, hy1⟩⟩,
      by rw [← hz2]; exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero hp0 hq0) hs),
      ht1.symm.trans htrp, ht2.symm.trans htrq⟩
  · intro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2' heq
    obtain ⟨_, hp1, hq1, hpq1, _, _, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hp2, hq2, hpq2, _, _, _⟩ := Finset.mem_filter.mp h2'
    have hs1 : p1 + q1 ≠ 0 := fun h0 => hpq1 (eq_of_add_zero h0)
    have hs2 : p2 + q2 ≠ 0 := fun h0 => hpq2 (eq_of_add_zero h0)
    obtain ⟨hlam_eq, hy_eq⟩ := Prod.mk.inj heq
    have hz_eq : p1 * q1 / (p1 + q1) = p2 * q2 / (p2 + q2) := (Part2.frobEquiv E).injective
      (by change (p1 * q1 / (p1 + q1)) ^ 2 = (p2 * q2 / (p2 + q2)) ^ 2
          rw [hsq p1 q1 hs1, hsq p2 q2 hs2, hlam_eq, hy_eq])
    refine Prod.ext ?_ ?_
    · rw [show p1 = (p1 * q1 / (p1 + q1)) / (q1 / (p1 + q1)) by field_simp [hp1, hq1, hs1],
        show p2 = (p2 * q2 / (p2 + q2)) / (q2 / (p2 + q2)) by field_simp [hp2, hq2, hs2], hz_eq, hy_eq]
    · rw [show q1 = (p1 * q1 / (p1 + q1)) / (q1 / (p1 + q1) + 1) by rw [hy1_eq p1 q1 hs1]; field_simp [hp1, hq1, hs1],
        show q2 = (p2 * q2 / (p2 + q2)) / (q2 / (p2 + q2) + 1) by rw [hy1_eq p2 q2 hs2]; field_simp [hp2, hq2, hs2],
        hz_eq, hy_eq]
  · intro ⟨lam, y⟩ hly
    obtain ⟨hprod, hz20, htc1, htc2⟩ := Finset.mem_filter.mp hly
    obtain ⟨hlam, hy⟩ := Finset.mem_product.mp hprod; obtain ⟨hy0, hy1⟩ := mem_Ydom.mp hy
    have hy1' : y + 1 ≠ 0 := fun h0 => hy1 (eq_of_add_zero h0)
    set z := (Part2.frobEquiv E).symm (lam + 1 + y ^ 2 + y)
    have hz0 : z ≠ 0 := rt2_ne_zero hz20
    have hz2 : z ^ 2 = lam + 1 + y ^ 2 + y := Part2.frobEquiv_symm_sq _
    set p := z / y; set q' := z / (y + 1)
    have hpq_sum : p + q' = z / (y * (y + 1)) := by dsimp only [p, q']; field_simp [hy0, hy1']; linear_combination y * h2
    have hpq' : p ≠ q' := fun h =>
      div_ne_zero hz0 (mul_ne_zero hy0 hy1') (by rw [← hpq_sum, h, CharTwo.add_self_eq_zero])
    have hlam_eq : 1 + p * q' * (p * q' + 1) / (p + q') ^ 2 = lam := by
      rw [hpq_sum]; dsimp only [p, q']
      have h3 : 1 + z / y * (z / (y + 1)) * (z / y * (z / (y + 1)) + 1) / (z / (y * (y + 1))) ^ 2 =
          1 + y ^ 2 + y + z ^ 2 := by field_simp [hz0, hy0, hy1']; ring
      rw [h3, hz2]; linear_combination (1 + y ^ 2 + y) * h2
    have hy_eq : q' / (p + q') = y := by rw [hpq_sum]; dsimp only [q']; field_simp [hz0, hy0, hy1']
    obtain ⟨ht1, ht2, _⟩ := trace_collapse_yz tr htr_sq htr1 hy0 hy1 (lam := lam)
    exact ⟨(p, q'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero hz0 hy0,
      div_ne_zero hz0 hy1', hpq', ht1.trans htc1, ht2.trans htc2, hlam_eq.symm ▸ hlam⟩,
      Prod.ext hlam_eq hy_eq⟩

/-- Character expansion `4 M_k = S₁ + S₂ + S₃ + S₄ - Z₀`. -/
lemma four_Mcount_eq_char_sums (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr1 : tr 1 = 0) (g : E) (k : ZMod 3) :
    4 * Mcount tr g k =
      (∑ _lam ∈ Cset g k, ∑ _y ∈ (Ydom : Finset E), (1 : ℤ))
        + (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y)))
        + (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y + 1))))
        + (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y ^ 2 + y))))
        - 4 * (((Cset g k ×ˢ (Ydom : Finset E)).filter (fun p : E × E => p.1 + 1 + p.2 ^ 2 + p.2 = 0)).card : ℤ) := by
  rw [card_PQ_eq_card_LY tr htr_sq htr1 g k]
  have hind : ∀ lam ∈ Cset g k, ∀ y ∈ (Ydom : Finset E),
      (if lam + 1 + y ^ 2 + y ≠ 0 ∧ tr ((Part2.frobEquiv E).symm lam / y) = 0 ∧
          tr ((Part2.frobEquiv E).symm lam / (y + 1)) = 0 then (4 : ℤ) else 0) =
        1 + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y))
          + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y + 1)))
          + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y ^ 2 + y)))
          - (if lam + 1 + y ^ 2 + y = 0 then 4 else 0) := fun lam _ y hy => by
    obtain ⟨hy0, hy1⟩ := mem_Ydom.mp hy
    obtain ⟨ht1, ht2, htsum⟩ := trace_collapse_yz tr htr_sq htr1 hy0 hy1 (lam := lam)
    have hprod : (1 + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y))) *
        (1 + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y + 1)))) =
        1 + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y))
          + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y + 1)))
          + Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y ^ 2 + y))) := by
      rw [← htsum, Part2.signZ2_add]; ring
    rw [← hprod]
    by_cases hz : lam + 1 + y ^ 2 + y = 0
    · have hz0 : (Part2.frobEquiv E).symm (lam + 1 + y ^ 2 + y) = 0 := (rt2_eq_zero_iff _).mpr hz
      have h10 : tr ((Part2.frobEquiv E).symm lam / y) = 0 := by rw [← ht1, hz0, zero_div, map_zero]
      have h20 : tr ((Part2.frobEquiv E).symm lam / (y + 1)) = 0 := by rw [← ht2, hz0, zero_div, map_zero]
      simp [hz, h10, h20, Part2.signZ2_zero]
    · simp only [hz, ↓reduceIte, sub_zero]
      by_cases h1 : tr ((Part2.frobEquiv E).symm lam / y) = 0 <;>
        by_cases h2' : tr ((Part2.frobEquiv E).symm lam / (y + 1)) = 0 <;>
        simp [Part2.signZ2, hz, h1, h2']
  have h4LY : 4 * (((Cset g k ×ˢ (Ydom : Finset E)).filter (fun ly : E × E =>
        ly.1 + 1 + ly.2 ^ 2 + ly.2 ≠ 0 ∧ tr ((Part2.frobEquiv E).symm ly.1 / ly.2) = 0 ∧
          tr ((Part2.frobEquiv E).symm ly.1 / (ly.2 + 1)) = 0)).card : ℤ) =
      ∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E),
        (if lam + 1 + y ^ 2 + y ≠ 0 ∧ tr ((Part2.frobEquiv E).symm lam / y) = 0 ∧
          tr ((Part2.frobEquiv E).symm lam / (y + 1)) = 0 then (4 : ℤ) else 0) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hZ0 : 4 * (((Cset g k ×ˢ (Ydom : Finset E)).filter
        (fun p : E × E => p.1 + 1 + p.2 ^ 2 + p.2 = 0)).card : ℤ) =
      ∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), (if lam + 1 + y ^ 2 + y = 0 then (4 : ℤ) else 0) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h4LY, hZ0, Finset.sum_congr rfl (fun lam hlam => Finset.sum_congr rfl (fun y hy => hind lam hlam y hy))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
lemma eval_S2_S3 (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) {g : E} (hg : g ≠ 0) (k : ZMod 3) :
    (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y))) =
      -((C0 : Finset E).card : ℤ) - Kperiod tr g k ∧
    (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y + 1)))) =
      -((C0 : Finset E).card : ℤ) - Kperiod tr g k := by
  have hinner : ∀ lam ∈ Cset g k, (∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y))) =
        -1 - Part2.signZ2 (tr lam) := fun lam hlam => by
    set c := (Part2.frobEquiv E).symm lam
    have hc0 : c ≠ 0 := rt2_ne_zero (Cset_ne_zero hg hlam)
    have hinv : (∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr (c / y))) =
        ∑ u ∈ (Ydom : Finset E), Part2.signZ2 (tr (c * u)) :=
      Finset.sum_bij (fun y _ => y⁻¹)
        (fun y hy => mem_Ydom.mpr ⟨inv_ne_zero (mem_Ydom.mp hy).1, fun h => (mem_Ydom.mp hy).2 (inv_eq_one.mp h)⟩)
        (fun _ _ _ _ h => inv_injective h)
        (fun u hu => ⟨u⁻¹, mem_Ydom.mpr ⟨inv_ne_zero (mem_Ydom.mp hu).1,
          fun h => (mem_Ydom.mp hu).2 (inv_eq_one.mp h)⟩, inv_inv u⟩)
        (fun _ _ => by rw [div_eq_mul_inv])
    rw [hinv]
    have htot : (∑ u : E, Part2.signZ2 (tr (c * u))) = 0 := by
      rw [Part2.sum_signZ2_mul tr htr_ne c]; simp only [hc0, ↓reduceIte]
    have hA := Finset.add_sum_erase Finset.univ (fun u : E => Part2.signZ2 (tr (c * u))) (Finset.mem_univ (0 : E))
    have hB := Finset.add_sum_erase ((Finset.univ : Finset E).erase 0)
      (fun u : E => Part2.signZ2 (tr (c * u))) (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)
    change Part2.signZ2 (tr (c * 1)) + ∑ u ∈ (Ydom : Finset E), Part2.signZ2 (tr (c * u)) = _ at hB
    rw [mul_zero, map_zero, Part2.signZ2_zero, htot] at hA; rw [mul_one, tr_rt2 tr htr_sq lam] at hB; linarith
  have hS2 : (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y))) =
      -((C0 : Finset E).card : ℤ) - Kperiod tr g k := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const,
      Cset_card hg k, nsmul_eq_mul]; unfold Kperiod; ring
  have hS3 : (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y + 1)))) =
      ∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / y)) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_bij (fun y _ => y + 1)
      (fun y hy => mem_Ydom.mpr ⟨fun h => (mem_Ydom.mp hy).2 (eq_of_add_zero h),
        fun h => (mem_Ydom.mp hy).1 (add_eq_right.mp h)⟩)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun u hu => ⟨u + 1, mem_Ydom.mpr ⟨fun h => (mem_Ydom.mp hu).2 (eq_of_add_zero h),
        fun h => (mem_Ydom.mp hu).1 (add_eq_right.mp h)⟩,
        by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩)
      (fun _ _ => rfl))
  exact ⟨hS2, hS3.trans hS2⟩

/-- Evaluation of `S₄` via the Kloosterman–Fubini swap. -/
lemma eval_S4_fubini (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) {ω g : E} (hω : ω ^ 2 + ω = 1)
    (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) (k : ZMod 3) :
    (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y ^ 2 + y)))) =
      -((C0 : Finset E).card : ℤ) + ∑ j : ZMod 3, Kperiod tr g (-j) * Kperiod tr g (2 * k + j) := by
  have hstep1 : (∑ lam ∈ Cset g k, ∑ y ∈ (Ydom : Finset E),
      Part2.signZ2 (tr ((Part2.frobEquiv E).symm lam / (y ^ 2 + y)))) =
      ∑ c ∈ Cset g (2 * k), ∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr (c / (y ^ 2 + y))) :=
    Finset.sum_bij (fun lam _ => (Part2.frobEquiv E).symm lam)
      (fun _ hlam => Cset_rt2_mem hg hlam) (fun _ _ _ _ h => (Part2.frobEquiv E).symm.injective h)
      (fun c hc => ⟨c ^ 2, by have h := Cset_sq_mem hg hc; rwa [zmod3_two_mul_two k] at h, rt2_sq c⟩)
      (fun _ _ => rfl)
  rw [hstep1]
  have hinner : ∀ c ∈ Cset g (2 * k), (∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr (c / (y ^ 2 + y)))) =
        -1 + ∑ v ∈ (Finset.univ : Finset E).erase 0,
          Part2.signZ2 (tr v⁻¹) * Part2.signZ2 (tr (c * v)) := fun c hc => by
    have hc0 : c ≠ 0 := Cset_ne_zero hg hc
    set Hnz := ((Finset.univ : Finset E).erase 0).filter (fun u => tr u = 0)
    have hmaps : ∀ y ∈ (Ydom : Finset E), y ^ 2 + y ∈ Hnz := fun y hy => by
      obtain ⟨hy0, hy1⟩ := mem_Ydom.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨by rw [show y ^ 2 + y = y * (y + 1) by ring]; exact mul_ne_zero hy0 (fun h => hy1 (eq_of_add_zero h)),
         Finset.mem_univ _⟩, Part2.tr_artin_schreier_zero tr htr_sq y⟩
    have h2H : (∑ y ∈ (Ydom : Finset E), Part2.signZ2 (tr (c / (y ^ 2 + y)))) =
        2 * ∑ u ∈ Hnz, Part2.signZ2 (tr (c / u)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      obtain ⟨hu_nz, htru⟩ := Finset.mem_filter.mp hu
      have hu0 := (Finset.mem_erase.mp hu_nz).1
      have heq : (Ydom : Finset E).filter (fun y => y ^ 2 + y = u) =
          Finset.univ.filter (fun y : E => y ^ 2 + y = u) := by
        ext y; simp only [Finset.mem_filter, mem_Ydom, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨⟨fun h0 => hu0 (by rw [← h, h0]; ring),
          fun h1 => hu0 (by rw [← h, h1]; simp [CharTwo.add_self_eq_zero])⟩, h⟩⟩
      rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
        Finset.sum_const, heq, card_as_fiber tr htr_sq htr_ne u]
      simp only [htru, ↓reduceIte, nsmul_eq_mul]; norm_num
    have hinvH : 2 * (∑ u ∈ Hnz, Part2.signZ2 (tr (c / u))) =
        ∑ v ∈ (Finset.univ : Finset E).erase 0, (1 + Part2.signZ2 (tr v⁻¹)) * Part2.signZ2 (tr (c * v)) := by
      have h1 : 2 * (∑ u ∈ Hnz, Part2.signZ2 (tr (c / u))) =
          ∑ u ∈ (Finset.univ : Finset E).erase 0, (1 + Part2.signZ2 (tr u)) * Part2.signZ2 (tr (c / u)) := by
        have hpt : ∀ u : E, (1 + Part2.signZ2 (tr u)) * Part2.signZ2 (tr (c / u)) =
            if tr u = 0 then 2 * Part2.signZ2 (tr (c / u)) else 0 := fun u => by
          unfold Part2.signZ2; split_ifs <;> ring
        simp_rw [hpt, ← Finset.sum_filter, ← Finset.mul_sum]; rfl
      rw [h1]; exact Finset.sum_bij (fun u _ => u⁻¹)
        (fun u hu => Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => inv_injective h)
        (fun v hv => ⟨v⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hv).1,
          Finset.mem_univ _⟩, inv_inv v⟩)
        (fun _ _ => by rw [inv_inv, div_eq_mul_inv])
    rw [h2H, hinvH]; simp_rw [add_mul, one_mul]; rw [Finset.sum_add_distrib]; congr 1
    have htot := Part2.sum_signZ2_mul tr htr_ne c; simp only [hc0, ↓reduceIte] at htot
    have hA := Finset.add_sum_erase Finset.univ (fun v : E => Part2.signZ2 (tr (c * v))) (Finset.mem_univ (0 : E))
    rw [mul_zero, map_zero, Part2.signZ2_zero, htot] at hA; linarith
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
    Cset_card hg (2 * k), nsmul_eq_mul, mul_neg_one]; congr 1
  rw [Finset.sum_comm, sum_erase_zero_eq_sum_Cset hω hg hgnc]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hfac : ∀ v ∈ Cset g j, (∑ c ∈ Cset g (2 * k), Part2.signZ2 (tr v⁻¹) * Part2.signZ2 (tr (c * v))) =
        Part2.signZ2 (tr v⁻¹) * Kperiod tr g (2 * k + j) := fun v hv => by
    rw [← Finset.mul_sum]; congr 1; unfold Kperiod
    refine Finset.sum_bij (fun c _ => c * v) (fun _ hc => Cset_mul_mem hg hc hv)
      (fun _ _ _ _ h => mul_right_cancel₀ (Cset_ne_zero hg hv) h) ?_ (fun _ _ => rfl)
    intro w hw
    refine ⟨w * v⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ (Cset_ne_zero hg hv), mul_one]⟩
    have h := Cset_mul_mem hg hw (Cset_inv_mem hg hv)
    rwa [show (2 * k + j) + (-j) = 2 * k by ring] at h
  rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul]; congr 1; unfold Kperiod
  exact Finset.sum_bij (fun v _ => v⁻¹) (fun _ hv => Cset_inv_mem hg hv)
    (fun _ _ _ _ h => inv_injective h)
    (fun u hu => ⟨u⁻¹, by simpa using Cset_inv_mem hg hu, inv_inv u⟩) (fun _ _ => rfl)
lemma eval_Z0 (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {g : E} (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) (k : ZMod 3) :
    4 * (((Cset g k ×ˢ (Ydom : Finset E)).filter
        (fun p : E × E => p.1 + 1 + p.2 ^ 2 + p.2 = 0)).card : ℤ) =
      8 * Tcount tr g k - (if k = 0 then 8 else 0) := by
  have h2 : (2 : E) = 0 := char2_two
  set Zset := (Cset g k ×ˢ (Ydom : Finset E)).filter (fun p : E × E => p.1 + 1 + p.2 ^ 2 + p.2 = 0)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Zset) (t := Cset g k)
    (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  have hrow : ∀ lam ∈ Cset g k, (Zset.filter (fun p : E × E => p.1 = lam)).card =
      if tr lam = 0 ∧ lam ≠ 1 then 2 else 0 := fun lam hlam => by
    by_cases h1 : lam = 1
    · subst h1; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨l, y⟩ hp rfl
      obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hp
      obtain ⟨hy0, hy1⟩ := mem_Ydom.mp (Finset.mem_product.mp hprod).2
      rcases mul_eq_zero.mp (by linear_combination hsum - h2 : y * (y + 1) = 0) with ha | hb
      · exact hy0 ha
      · exact hy1 (eq_of_add_zero hb)
    · have hbij : (Zset.filter (fun p : E × E => p.1 = lam)).card =
          (Finset.univ.filter (fun y : E => y ^ 2 + y = lam + 1)).card :=
        Finset.card_bij (fun (p : E × E) _ => p.2)
          (fun ⟨l, y⟩ hp => by
            obtain ⟨hz, rfl⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              eq_of_add_zero (by linear_combination (Finset.mem_filter.mp hz).2)⟩)
          (fun _ h1' _ h2' h => Prod.ext ((Finset.mem_filter.mp h1').2.trans (Finset.mem_filter.mp h2').2.symm) h)
          (fun y hy => by
            have hy' := (Finset.mem_filter.mp hy).2
            have h10 : lam + 1 ≠ 0 := fun h0 => h1 (eq_of_add_zero h0)
            refine ⟨(lam, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlam,
              mem_Ydom.mpr ⟨fun h => h10 (by dsimp only at h; rw [← hy', h]; ring),
                fun h => h10 (by dsimp only at h; rw [← hy', h]; simp [CharTwo.add_self_eq_zero])⟩⟩,
              by linear_combination hy' + (lam + 1) * h2⟩, rfl⟩, rfl⟩)
      rw [hbij, card_as_fiber tr htr_sq htr_ne, map_add, htr1, add_zero]
      by_cases ht : tr lam = 0 <;> simp [h1, ht]
  rw [hfib, Finset.sum_congr rfl hrow, Nat.cast_sum]
  have hpt : ∀ lam : E, ((if tr lam = 0 ∧ lam ≠ 1 then 2 else 0 : ℕ) : ℤ) =
      if tr lam = 0 ∧ lam ≠ 1 then 2 else 0 := fun _ => by split_ifs <;> norm_num
  have hfilt : (Cset g k).filter (fun a => tr a = 0 ∧ a ≠ 1) =
      ((Cset g k).filter (fun a => tr a = 0)).erase 1 := by ext a; simp [and_comm, and_left_comm]
  simp_rw [hpt, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_Cset_tr_erase_one tr htr1 hg hgnc k]
  split_ifs <;> ring

/-- **Closed form for `12 M_κ` (100% real integer proof):**
`12 M₀ = q² - 8q + 40 - 12G` and `12 M₁ = 12 M₂ = q² - 11q + 16 + 6G`. -/
theorem twelve_Mcount_closed_form (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {ω g : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E)) (k : ZMod 3) :
    12 * Mcount tr g k =
      if k = 0 then (Fintype.card E : ℤ) ^ 2 - 8 * (Fintype.card E : ℤ) + 40 - 12 * Gval tr g
      else (Fintype.card E : ℤ) ^ 2 - 11 * (Fintype.card E : ℤ) + 16 + 6 * Gval tr g := by
  have h4M := four_Mcount_eq_char_sums tr htr_sq htr1 g k
  obtain ⟨hS2, hS3⟩ := eval_S2_S3 tr htr_sq htr_ne hg k
  have hS4 := eval_S4_fubini tr htr_sq htr_ne hω hg hgnc k
  have hZ0 := eval_Z0 tr htr_sq htr_ne htr1 hg hgnc k
  have hS1 : (∑ _lam ∈ Cset g k, ∑ _y ∈ (Ydom : Finset E), (1 : ℤ)) =
      ((C0 : Finset E).card : ℤ) * ((Fintype.card E : ℤ) - 2) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Cset_card hg k, card_Ydom]
    have h4 := four_le_card_of_omega hω
    rw [Nat.cast_sub (by omega : 2 ≤ Fintype.card E)]; norm_num
  rw [hS1, hS2, hS3, hS4, hZ0] at h4M
  have hC0 : 3 * ((C0 : Finset E).card : ℤ) = (Fintype.card E : ℤ) - 1 := by
    have h3 := three_mul_card_C0 hω; have h1 : 1 ≤ Fintype.card E := Fintype.card_pos; omega
  have h3C : 3 * (((C0 : Finset E).card : ℤ) * ((Fintype.card E : ℤ) - 2)) =
      ((Fintype.card E : ℤ) - 1) * ((Fintype.card E : ℤ) - 2) := by rw [← mul_assoc, hC0]
  obtain ⟨hG0, hG1, hG2⟩ := three_Kperiod_eq_Gval tr htr_sq htr_ne hω hg hgnc
  obtain ⟨hQ0, hQ1⟩ := Kperiod_quad_sums tr htr_sq htr_ne hω hg hgnc
  have hK12 := Kperiod_one_eq_two tr htr_sq hg
  have h6T := six_Tcount_eq tr htr_sq htr_ne hω hg hgnc k
  rcases zmod3_cases k with rfl | rfl | rfl
  · simp only [↓reduceIte] at h4M h6T ⊢; rw [zmod3_sum] at h4M
    have hq : 3 * (Kperiod tr g (-0) * Kperiod tr g (2 * 0 + 0) + Kperiod tr g (-1) * Kperiod tr g (2 * 0 + 1) +
        Kperiod tr g (-2) * Kperiod tr g (2 * 0 + 2)) = 2 * (Fintype.card E : ℤ) + 1 := by
      change 3 * (Kperiod tr g 0 * Kperiod tr g 0 + Kperiod tr g 2 * Kperiod tr g 1 + Kperiod tr g 1 * Kperiod tr g 2) = _
      rw [← hK12]; linear_combination hQ0
    linarith
  · simp only [zmod3_one_ne_zero, ↓reduceIte] at h4M h6T ⊢; rw [zmod3_sum] at h4M
    have hq : 3 * (Kperiod tr g (-0) * Kperiod tr g (2 * 1 + 0) + Kperiod tr g (-1) * Kperiod tr g (2 * 1 + 1) +
        Kperiod tr g (-2) * Kperiod tr g (2 * 1 + 2)) = 1 - (Fintype.card E : ℤ) := by
      change 3 * (Kperiod tr g 0 * Kperiod tr g 2 + Kperiod tr g 2 * Kperiod tr g 0 + Kperiod tr g 1 * Kperiod tr g 1) = _
      rw [← hK12]; linear_combination hQ1
    linarith
  · simp only [zmod3_two_ne_zero, ↓reduceIte] at h4M h6T ⊢; rw [zmod3_sum] at h4M
    have hq : 3 * (Kperiod tr g (-0) * Kperiod tr g (2 * 2 + 0) + Kperiod tr g (-1) * Kperiod tr g (2 * 2 + 1) +
        Kperiod tr g (-2) * Kperiod tr g (2 * 2 + 2)) = 1 - (Fintype.card E : ℤ) := by
      change 3 * (Kperiod tr g 0 * Kperiod tr g 1 + Kperiod tr g 2 * Kperiod tr g 2 + Kperiod tr g 1 * Kperiod tr g 0) = _
      rw [← hK12]; linear_combination hQ1
    linarith

end RealMkappaEvaluation

/-! ## §5. Even-`f` exact `S₂₂`, exact `9 ∑ φ`, and `9 ∑ φ ≤ 5 q² − q` -/

section EvenDegPhiBound

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical

/-- **Exact even-`f` fourth factorial moment `S₂₂`.** -/
theorem sum_fall2Z_mul_fall2Z_even (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {ω g ξ : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E))
    {k : ZMod 3} (hξ : ξ ∈ Cset g k) :
    (∑ b : E, ∑ c : E, Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      if k = 0 then (Fintype.card E : ℤ) ^ 2 - 4 * (Fintype.card E : ℤ) + 8 - 4 * Gval tr g
      else (Fintype.card E : ℤ) ^ 2 - 7 * (Fintype.card E : ℤ) + 8 + 2 * Gval tr g := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E)),
    sum_fall2Z_b_zero hω ξ, sum_fall2Z_b_nz tr htr_sq htr_ne htr1 hω hg hξ]
  have hcyc := nine_cycCount_eq tr htr_sq htr_ne htr1 hω hg hgnc hξ
  have h6T := six_Tcount_eq tr htr_sq htr_ne hω hg hgnc k
  have h12M := twelve_Mcount_closed_form tr htr_sq htr_ne htr1 hω hg hgnc k
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] at hcyc h6T h12M ⊢ <;> linarith

/-- **Exact even-`f` defect sum `9 ∑_{b, c} φ(N_b(c), N_b(c + ξ))`.** -/
theorem nine_sum_phi_even_exact (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0)
    {ω g ξ : E} (hω : ω ^ 2 + ω = 1) (hg : g ≠ 0) (hgnc : g ∉ (C0 : Finset E))
    {k : ZMod 3} (hξ : ξ ∈ Cset g k) :
    9 * (∑ b : E, ∑ c : E, Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + ξ))) =
      if k = 0 then 5 * (Fintype.card E : ℤ) ^ 2 - 7 * (Fintype.card E : ℤ) - 4 - 6 * Gval tr g
      else 5 * (Fintype.card E : ℤ) ^ 2 - 4 * (Fintype.card E : ℤ) + 2 + 3 * Gval tr g := by
  have hξ0 : ξ ≠ 0 := Cset_ne_zero hg hξ
  have hred := Part18b1.sum_phi54_eq_moments_lines Part18b1.Nbc ξ hξ0
    (fun _ _ hc => Part18b1.Nbc_values hc) Part18b1.Nbc_zero_zero (fun _ hb => Part18b1.Nbc_zero_of_ne_zero hb)
  have hσ : Function.Involutive (fun c : E => c + ξ) := fun c => by
    dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hσ' : ∀ c : E, c + ξ + ξ = c := hσ
  have hSig1 : (∑ b : E, ∑ c : E, Part18b1.Nbc b c) = (Fintype.card E : ℤ) ^ 2 := by
    simp_rw [Part18b1.sum_Nbc]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hSig2 : (∑ b : E, ∑ c : E, Part18b1.Nbc b (c + ξ)) = (Fintype.card E : ℤ) ^ 2 := by
    rw [← hSig1]; exact Finset.sum_congr rfl (fun b _ => Fintype.sum_equiv hσ.toPerm _ _ (fun _ => rfl))
  have hS20 := Part18b1.sum_fall2Z_Nbc (E := E)
  have hS20' : (∑ b : E, ∑ c : E, Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 1) := by
    rw [← hS20]; exact Finset.sum_congr rfl (fun b _ => Fintype.sum_equiv hσ.toPerm _ _ (fun _ => rfl))
  have hS21 := Part18b1.sum_fall2Z_mul_Nbc hξ0
  have hS21' : (∑ b : E, ∑ c : E, Part18b1.Nbc b c * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      ((Fintype.card E : ℤ) - 1) * ((Fintype.card E : ℤ) - 2) := by
    rw [← hS21]; exact Finset.sum_congr rfl (fun b _ => Fintype.sum_equiv hσ.toPerm
      (fun c => Part18b1.Nbc b c * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ)))
      (fun c => Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.Nbc b (c + ξ))
      (fun c => by
        change Part18b1.Nbc b c * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ)) =
          Part18b1.fall2Z (Part18b1.Nbc b (c + ξ)) * Part18b1.Nbc b (c + ξ + ξ)
        rw [hσ' c]; ring))
  have hS22 := sum_fall2Z_mul_fall2Z_even tr htr_sq htr_ne htr1 hω hg hgnc hξ
  have hld := six_lineDefect_even tr htr_sq htr_ne htr1 hω hg hgnc hξ
  simp only [hSig1, hSig2, hS20, hS20', hS21, hS21'] at hred
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] at hS22 hld ⊢ <;> linarith

/-- **Even-`f` sharp defect bound `9 ∑ φ ≤ 5 q² - q`** (from `G² = q` and `q ≥ 4` alone). -/
theorem sum_phi_le_five_ninths_sub_q_of_tr_zero (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (htr1 : tr 1 = 0) {ξ : E} (hξ : ξ ≠ 0) :
    9 * (∑ b : E, ∑ c : E, Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + ξ))) ≤
      5 * (Fintype.card E : ℤ) ^ 2 - (Fintype.card E : ℤ) := by
  obtain ⟨ω, hω⟩ := exists_omega tr htr_sq htr_ne htr1
  obtain ⟨g, hg, hgnc⟩ := exists_noncube hω
  obtain ⟨k, hξk⟩ := exists_coset_of_ne_zero hω hg hgnc hξ
  have hex := nine_sum_phi_even_exact tr htr_sq htr_ne htr1 hω hg hgnc hξk
  have hG2 := Gval_sq_eq_card tr htr_sq htr_ne hω hg hgnc
  have hq4 : 4 ≤ (Fintype.card E : ℤ) := by exact_mod_cast four_le_card_of_omega hω
  have hGbd : -(Fintype.card E : ℤ) + 1 ≤ Gval tr g ∧ Gval tr g ≤ (Fintype.card E : ℤ) - 1 :=
    ⟨by nlinarith, by nlinarith⟩
  by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] at hex <;> linarith

end EvenDegPhiBound

/-! ## §6. Even-degree and parity-free `5/9` local Walsh theorems (`Part17b`, `Part17c`, `Part17e`) -/

section ParityFreeFiveNinths

open scoped Classical

theorem trE_one_eq_zero_of_even_deg {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (heven : Even P.natDegree) : Part17b.trE P hP 1 = 0 := by
  have hmk1 : (1 : AdjoinRoot P) = AdjoinRoot.mk P 1 := (map_one (AdjoinRoot.mk P)).symm
  rw [hmk1, Part17b.trE_mk hP h1, mul_one, Part11.resInf_eq_coeff h1,
    Part11.modByMonic_eq_self_of_natDegree_lt hP (Polynomial.natDegree_derivative_lt (by omega)),
    Polynomial.coeff_derivative]
  have hsub : P.natDegree - 1 + 1 = P.natDegree := by omega
  have hcast : ((P.natDegree - 1 : ℕ) : ZMod 2) + 1 = (P.natDegree : ZMod 2) := by
    have h' := congrArg (Nat.cast (R := ZMod 2)) hsub; simpa using h'
  rw [hsub, hP.coeff_natDegree, one_mul, hcast]
  rcases heven with ⟨k, hk⟩; rw [hk]; push_cast; exact CharTwo.add_self_eq_zero _

theorem sum_abs_walsh_nine_le_five_cube_of_tr_zero {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0)
    (htr1 : tr 1 = 0) (σ D η : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    9 * (∑ p : E × E, |Part2.walsh2D tr σ D η p.1 p.2|) ≤ 5 * (Fintype.card E : ℤ) ^ 3 := by
  rw [Part18b2.sum_abs_walsh_eq_q_mul_sum_phi tr htr_sq htr_ne σ D η hD hη]
  have hphi := sum_phi_le_five_ninths_sub_q_of_tr_zero tr htr_sq htr_ne htr1 (Part18b2.walshXi_ne_zero hD hη)
  have hq : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (show 9 * (∑ b : E, ∑ c : E,
      Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + Part18b2.walshXi D η))) ≤
      5 * (Fintype.card E : ℤ) ^ 2 by linarith) hq
  linarith

theorem local_l1_five_ninths_of_tr_zero {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0)
    (htr1 : tr 1 = 0) (σ D η : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ) / (Fintype.card E : ℝ)) /
      (Fintype.card E : ℝ) ^ 2 ≤ (5 / 9 : ℝ) := by
  have h9 := sum_abs_walsh_nine_le_five_cube_of_tr_zero tr htr_sq htr_ne htr1 σ D η hD hη
  rw [← Finset.sum_div, div_div, show (Fintype.card E : ℝ) * (Fintype.card E : ℝ) ^ 2 = (Fintype.card E : ℝ) ^ 3 by ring]
  have hcast : (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ)) =
      ((∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℝ) := by simp [Int.cast_sum]
  rw [hcast, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3)]
  have h9r : ((9 * (∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℤ) : ℝ) ≤
      ((5 * (Fintype.card E : ℤ) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h9
  push_cast at h9r; linarith

/-- **Headline Theorem (even degree, normalized `Part17b` form, `(O4)`).** -/
theorem double_frob_simple_prime_local_l1_five_ninths_even_deg
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P) (heven : Even P.natDegree)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|(Part17b.walshChiLocal P hP F₁ h₀ p)| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (5 / 9 : ℝ) :=
  local_l1_five_ninths_of_tr_zero
    (Part17b.trE P hP) (Part17b.trE_sq hP (Irreducible.natDegree_pos hIrr))
    (Part17b.trE_ne_zero hP (Irreducible.natDegree_pos hIrr) hIrr)
    (trE_one_eq_zero_of_even_deg hP (Irreducible.natDegree_pos hIrr) heven)
    (Part17b.sigmaRoot P) (Part17b.dLocal P F₁) (Part17b.etaLocal P h₀)
    (Part17b.dLocal_ne_zero P F₁ hP1 hP2) (Part17b.etaLocal_ne_zero P h₀ hh0)

/-- **Parity-Free Headline Theorem (normalized `Part17b` form).** -/
theorem double_frob_simple_prime_local_l1_five_ninths {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|(Part17b.walshChiLocal P hP F₁ h₀ p)| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (5 / 9 : ℝ) := by
  rcases Nat.even_or_odd P.natDegree with heven | hodd
  · exact double_frob_simple_prime_local_l1_five_ninths_even_deg hP hIrr heven hP1 hP2 hh0
  · exact Part18b2.double_frob_simple_prime_local_l1_five_ninths_odd_deg hP hIrr hodd hP1 hP2 hh0

/-- **Parity-Free Headline Theorem (unnormalized `Part17b` form).** -/
theorem double_frob_simple_prime_local_l1_five_ninths_unnorm {P F₁ h₀ : (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (∑ p : AdjoinRoot P × AdjoinRoot P, (|(Part17b.walshChiLocal P hP F₁ h₀ p)| : ℝ)) ≤
      (5 / 9 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
  have hl1 := double_frob_simple_prime_local_l1_five_ninths hP hIrr hP1 hP2 hh0
  set q : ℝ := (Fintype.card (AdjoinRoot P) : ℝ)
  rw [← Finset.sum_div, div_div, show q * q ^ 2 = q ^ 3 by ring,
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3)] at hl1
  rwa [show q ^ 3 = (2 : ℝ) ^ (3 * P.natDegree) by
    dsimp only [q]; rw [Part17b.card_adjoinRoot_zmod2 P hP]; push_cast; rw [← pow_mul, mul_comm]] at hl1

/-- **Parity-Free Headline Theorem (`Part17c` general-shift `walshChiP` form).** -/
theorem walsh_chiP_l1_five_ninths (F₁ h₀ P : (ZMod 2)[X]) (hP : P.Monic) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) :
    (∑ p : AdjoinRoot P × AdjoinRoot P, (|Part17c.walshChiP F₁ h₀ P hP p| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (5 / 9 : ℝ) := by
  have hdeg : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  have hsum : (∑ p : AdjoinRoot P × AdjoinRoot P, |Part17c.walshChiP F₁ h₀ P hP p|) =
      ∑ p : AdjoinRoot P × AdjoinRoot P, |Part17b.walshChiLocal P hP F₁ h₀ p| := by
    rw [Finset.sum_congr rfl (fun p _ => by rw [Part17c.walshChiP_eq_walshChiPfield F₁ h₀ P hP hdeg hIrr p])]
    refine Fintype.sum_equiv (Part17c.shearTShiftEquiv P F₁ h₀) _ _ (fun p => ?_)
    have heq : Part17c.shearTShiftEquiv P F₁ h₀ p =
        Part17c.shearT P h₀ (p.1 + Part17c.shearAlpha P F₁ h₀, p.2 + Part17c.shearBeta P F₁ h₀) := rfl
    rw [heq, Part17c.walshChiPfield_eq P F₁ h₀ hP hh0 hP1 hP2 p.1 p.2, abs_mul, Part2.abs_signZ2, one_mul]
  have hl1 := double_frob_simple_prime_local_l1_five_ninths hP hIrr hP1 hP2 hh0
  rw [← Finset.sum_div] at hl1 ⊢
  have hcast : (∑ p : AdjoinRoot P × AdjoinRoot P, (|Part17c.walshChiP F₁ h₀ P hP p| : ℝ)) =
      ∑ p : AdjoinRoot P × AdjoinRoot P, (|Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ) := by
    have h1 : (∑ p : AdjoinRoot P × AdjoinRoot P, (|Part17c.walshChiP F₁ h₀ P hP p| : ℝ)) =
        ((∑ p : AdjoinRoot P × AdjoinRoot P, |Part17c.walshChiP F₁ h₀ P hP p| : ℤ) : ℝ) := by simp [Int.cast_sum]
    have h2 : (∑ p : AdjoinRoot P × AdjoinRoot P, (|Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ)) =
        ((∑ p : AdjoinRoot P × AdjoinRoot P, |Part17b.walshChiLocal P hP F₁ h₀ p| : ℤ) : ℝ) := by simp [Int.cast_sum]
    rw [h1, h2, hsum]
  rwa [hcast]

/-- **Parity-Free Headline Theorem (`Part17e.localWalsh` unnormalized form):**
`∑_{u, t} |localWalsh P (chiP F₁ h₀) u t| ≤ (5 / 9) · 2 ^ (3 * P.natDegree)` for ALL
monic irreducible `P ∥ F₁`, `P ∤ h₀` (both odd and even `P.natDegree`). -/
theorem sum_abs_localWalsh_five_ninths {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀)) :
    (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Part17e.localWalsh P (Part17c.chiP F₁ h₀) u.1 t.1| : ℝ)) ≤
      (5 / 9 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
  have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  let _ : Fact (Irreducible P) := ⟨hIrr⟩; let _ : CharP (AdjoinRoot P) 2 := Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Part17b.fintypeAdjoinRoot P hP; let _ : DecidableEq (AdjoinRoot P) := Classical.decEq _
  obtain ⟨ι, hι⟩ := Part17g.exists_inv_derivative hP h1 hIrr
  let e := Part17g.degLTEquivAdjoinRootMul hP h1 hι
  have he : ∀ u : Polynomial.degreeLT (ZMod 2) P.natDegree, e u = AdjoinRoot.mk P (ι * u.1) := fun _ => rfl
  have hstep1 : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Part17e.localWalsh P (Part17c.chiP F₁ h₀) u.1 t.1| : ℝ)) =
      ∑ p : AdjoinRoot P × AdjoinRoot P, (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) p.1 p.2| : ℝ) := by
    have h0 : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|Part17e.localWalsh P (Part17c.chiP F₁ h₀) u.1 t.1| : ℝ)) =
        ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) (e u) (e t)| : ℝ) :=
      Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => by
        rw [Part17g.localWalsh_eq_walshAdjoin hP h1 (Part17c.chiP F₁ h₀) hι u.1 t.1, he u, he t]))
    have h1' : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) (e u) (e t)| : ℝ)) =
        ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree, ∑ t : AdjoinRoot P,
          (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) (e u) t| : ℝ) :=
      Finset.sum_congr rfl (fun u _ => Fintype.sum_equiv e _ _ (fun _ => rfl))
    rw [h0, h1']
    exact (Fintype.sum_equiv e _ (fun u : AdjoinRoot P =>
      ∑ t : AdjoinRoot P, (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) u t| : ℝ)) (fun _ => rfl)).trans
      (Fintype.sum_prod_type (fun p : AdjoinRoot P × AdjoinRoot P =>
        (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) p.1 p.2| : ℝ))).symm
  rw [hstep1]
  have hl1 := walsh_chiP_l1_five_ninths F₁ h₀ P hP hIrr hh0 hP1 hP2
  set q : ℝ := (Fintype.card (AdjoinRoot P) : ℝ)
  rw [← Finset.sum_div, div_div, show q * q ^ 2 = q ^ 3 by ring,
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3)] at hl1
  rwa [show q ^ 3 = (2 : ℝ) ^ (3 * P.natDegree) by
    dsimp only [q]; rw [Part17b.card_adjoinRoot_zmod2 P hP]; push_cast; rw [← pow_mul, mul_comm]] at hl1

end ParityFreeFiveNinths

end Char2Chowla.Part18b3

#print axioms Char2Chowla.Part18b3.sum_theta0_sq
#print axioms Char2Chowla.Part18b3.Gval_sq_eq_card
#print axioms Char2Chowla.Part18b3.six_lineDefect_even
#print axioms Char2Chowla.Part18b3.nine_cycCount_eq
#print axioms Char2Chowla.Part18b3.twelve_Mcount_closed_form
#print axioms Char2Chowla.Part18b3.sum_fall2Z_mul_fall2Z_even
#print axioms Char2Chowla.Part18b3.nine_sum_phi_even_exact
#print axioms Char2Chowla.Part18b3.sum_phi_le_five_ninths_sub_q_of_tr_zero
#print axioms Char2Chowla.Part18b3.double_frob_simple_prime_local_l1_five_ninths_even_deg
#print axioms Char2Chowla.Part18b3.double_frob_simple_prime_local_l1_five_ninths
#print axioms Char2Chowla.Part18b3.double_frob_simple_prime_local_l1_five_ninths_unnorm
#print axioms Char2Chowla.Part18b3.walsh_chiP_l1_five_ninths
#print axioms Char2Chowla.Part18b3.sum_abs_localWalsh_five_ninths
