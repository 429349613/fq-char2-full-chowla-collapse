import Char2Chowla.Part2DoubleFrobenius
import Char2Chowla.Part4FullSpaceL1
import Char2Chowla.Part5Char2PolyBridge
import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part12DoubleFrobeniusAndCRTPlancherel
import Char2Chowla.Part15aMod8HenselAndInfCancel
import Char2Chowla.Part15bFinitePlaceEulerCollapse
import Char2Chowla.Part15cEulerFactorBridge
import Char2Chowla.Part16EndToEndFullSpaceChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 17c: The Global Double-Frobenius Phase Bridge (Wave 97-A)

This module formalizes, over `(ZMod 2)[X]`, the following pieces of the Fruit 1 architecture.

1. **The explicit global phase `phiDF`** (`phiDF`), built from `Part11.resInf`.
2. **The local sign `chiP`** (`chiPaux`, `chiP`, `chiPfield`), which is `(A mod P, B mod P)`-local
   (`chiP_modByMonic`) and bounded by `1` (`abs_chiP_le_one`).
3. **The general-shift involution shear** (`chiPfield_eq_shear`): for `P ∤ h₀` and `P ∥ F₁`,
   `chiPfield` is `Part17b.chiLocal` precomposed with the explicit involution
   `shearS (a, b) = (a + σ² λ x, b + λ x)`, `x = a + σ² b`, `λ = (split1 h₀) / η`,
   times the affine character `(-1)^{trE (α a + β b + γ)}`.
4. **The Walsh bounds** (`walsh_chiP_abs_le`, `walsh_chiP_l1_two_thirds`): the `L^∞ ≤ 4 q` and
   `L¹ ≤ 2/3` bounds for the exact `degreeLT` Walsh sum of `chiP`, obtained by reindexing along
   `shearS` / `shearT`.
5. **Characteristic-2 integration by parts** (`resInf_mul_deriv_sq_eq_resInf_deriv`) and the
   residue-trace identifications `resInf M P = trE (mk M / mk P')` (`resInf_eq_trE`) and
   `resInf M (P ^ 2) = trE (mk M' / mk P' ^ 2)` (`resInf_sq_eq_trE`).
6. **The CRT split of the global phase** (`phiDF_crt_split`):
   `phiDF F₁ F₀ W = phiH F₁ F₀ W + ∑ P ∈ irredSupp (sqfreePart F₁), phiP F₁ F₀ W P`,
   together with the `(A mod H, B mod H)`-locality of `phiH` (`phiH_congr`, `phiH_modByMonic`).
7. **The squarefreeness criterion** (`squarefree_frob_iff_isCoprime`) and its Möbius corollary
   (`muZMod2_frob_eq_zero_of_not_isCoprime`).

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Char2Chowla.Part17c

open Polynomial Finset

/-! ## 1. The global Double-Frobenius phase -/

/-- The global Double-Frobenius phase.  For `F₀ = R + F₁ q` with `W` the inverse of `F₀`
modulo `F₁²`, this is `Part15b.finTrace F₁ R V q`. -/
noncomputable def phiDF (F₁ F₀ W : (ZMod 2)[X]) : ZMod 2 :=
  let B := Char2Chowla.Part5.split1 F₀
  let D := Char2Chowla.Part5.split1 F₁
  Char2Chowla.Part11.resInf (Polynomial.X * B ^ 2 * (B ^ 4 + Polynomial.X * D ^ 4) * W) (F₁ ^ 2) +
  Char2Chowla.Part11.resInf (Polynomial.X ^ 2 * D ^ 2 * (B ^ 4 + Polynomial.X * D ^ 4) * W ^ 2 +
    Polynomial.X * D ^ 2 * B ^ 2 * W) F₁

/-! ## 2. The local pure-cube phase and the local sign -/

/-- The pure-cube local phase at a prime `P`: the residue trace of
`(b + σ d) ^ 3 / (d ^ 2 (a + σ ^ 2 b))`, where `a = A mod P`, `b = B mod P`,
`d = (split1 F₁) mod P` and `σ ^ 4 = X mod P`. -/
noncomputable def localPhiSimple (P F₁ A B : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : ZMod 2 :=
  Char2Chowla.Part17b.trE P hP
    ((AdjoinRoot.mk P B + Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P F₁) ^ 3 /
      ((Char2Chowla.Part17b.dLocal P F₁) ^ 2 *
        (AdjoinRoot.mk P A + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P B)))

/-- The local sign at a prime `P`, in its typeclass-explicit form.  It vanishes exactly when
`P ∣ A² + X B²` or `P ∣ A² + X B² + h₀`. -/
noncomputable def chiPaux (P F₁ h₀ A B : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : ℤ :=
  let x := AdjoinRoot.mk P A + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P B
  if x = 0 ∨ x + Char2Chowla.Part17b.etaLocal P h₀ = 0 then 0
  else Char2Chowla.Part2.signZ2
    (localPhiSimple P F₁ A B hP +
      localPhiSimple P F₁ (A + Char2Chowla.Part5.split0 h₀)
        (B + Char2Chowla.Part5.split1 h₀) hP)

open Classical in
/-- The local sign at `P`, as a plain function of `P`, `A`, `B`. -/
noncomputable def chiP (F₁ h₀ : (ZMod 2)[X]) (P A B : (ZMod 2)[X]) : ℤ :=
  if hIrr : Irreducible P then
    @chiPaux P F₁ h₀ A B (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero) ⟨hIrr⟩
      (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero))
  else 0

/-! ## 3. Basic properties of `chiP` -/

/-- `AdjoinRoot.mk` is insensitive to reduction modulo `P`. -/
theorem mk_modByMonic (P A : (ZMod 2)[X]) :
    AdjoinRoot.mk P (A %ₘ P) = AdjoinRoot.mk P A := by
  refine AdjoinRoot.mk_eq_mk.mpr ⟨A /ₘ P, ?_⟩
  calc A %ₘ P - A = A %ₘ P - (A %ₘ P + P * (A /ₘ P)) := by rw [modByMonic_add_div A P]
    _ = -(P * (A /ₘ P)) := by ring
    _ = P * (A /ₘ P) :=
      (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero (P * (A /ₘ P)))).symm

/-- `AdjoinRoot.mk` is insensitive to reduction modulo `P` on the left summand. -/
theorem mk_modByMonic_add (P A C : (ZMod 2)[X]) :
    AdjoinRoot.mk P (A %ₘ P + C) = AdjoinRoot.mk P (A + C) := by
  rw [map_add, map_add, mk_modByMonic]

/-- `chiPaux` only depends on `(A mod P, B mod P)`. -/
theorem chiPaux_modByMonic (P F₁ h₀ A B : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    chiPaux P F₁ h₀ A B hP = chiPaux P F₁ h₀ (A %ₘ P) (B %ₘ P) hP := by
  simp only [chiPaux, localPhiSimple, mk_modByMonic, mk_modByMonic_add]

/-- `chiPaux` is bounded by `1`. -/
theorem abs_chiPaux_le_one (P F₁ h₀ A B : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    |chiPaux P F₁ h₀ A B hP| ≤ 1 := by
  simp only [chiPaux]
  split_ifs
  · simp
  · rw [Char2Chowla.Part2.abs_signZ2]

/-- `chiP` only depends on `(A mod P, B mod P)`. -/
theorem chiP_modByMonic (F₁ h₀ P A B : (ZMod 2)[X]) :
    chiP F₁ h₀ P A B = chiP F₁ h₀ P (A %ₘ P) (B %ₘ P) := by
  unfold chiP
  split_ifs with hIrr
  · exact @chiPaux_modByMonic P F₁ h₀ A B (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
      ⟨hIrr⟩ (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P
        (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero))
  · rfl

/-- `chiP` is bounded by `1`. -/
theorem abs_chiP_le_one (F₁ h₀ P A B : (ZMod 2)[X]) :
    |chiP F₁ h₀ P A B| ≤ 1 := by
  unfold chiP
  split_ifs with hIrr
  · exact @abs_chiPaux_le_one P F₁ h₀ A B (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
      ⟨hIrr⟩ (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P
        (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero))
  · simp

/-! ## 4. Reindexing `degreeLT` sums as sums over `AdjoinRoot P` -/

/-- The canonical bijection between polynomials of degree `< deg P` and `AdjoinRoot P`. -/
noncomputable def degreeLTEquivAdjoinRoot (P : (ZMod 2)[X]) (hP : P.Monic) (h1 : 1 ≤ P.natDegree) :
    Polynomial.degreeLT (ZMod 2) P.natDegree ≃ AdjoinRoot P :=
  Equiv.ofBijective (fun a => AdjoinRoot.mk P a.1)
    ⟨fun a b hab => by
      have hdvd : P ∣ a.1 - b.1 := AdjoinRoot.mk_eq_mk.mp hab
      have ha : a.1.natDegree < P.natDegree :=
        Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT a.2 h1
      have hb : b.1.natDegree < P.natDegree :=
        Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT b.2 h1
      have hsub : (a.1 - b.1).natDegree < P.natDegree := by
        calc (a.1 - b.1).natDegree ≤ max a.1.natDegree b.1.natDegree := natDegree_sub_le _ _
          _ < P.natDegree := max_lt ha hb
      have h0 : a.1 - b.1 = 0 := by
        by_contra hne
        obtain ⟨q, hq⟩ := hdvd
        have hq0 : q ≠ 0 := fun h => hne (by rw [hq, h, mul_zero])
        have hdeg : (a.1 - b.1).natDegree = P.natDegree + q.natDegree := by
          rw [hq, natDegree_mul hP.ne_zero hq0]
        omega
      exact Subtype.ext (sub_eq_zero.mp h0),
     fun z => by
      obtain ⟨r, rfl⟩ : ∃ r : (ZMod 2)[X], z = AdjoinRoot.mk P r :=
        AdjoinRoot.induction_on P z (fun r => ⟨r, rfl⟩)
      have hlt : (r %ₘ P).natDegree < P.natDegree :=
        Polynomial.natDegree_modByMonic_lt r hP (Char2Chowla.Part11.ne_one_of_one_le_natDegree h1)
      refine ⟨⟨r %ₘ P, ?_⟩, mk_modByMonic P r⟩
      rw [Polynomial.mem_degreeLT]
      calc (r %ₘ P).degree ≤ ((r %ₘ P).natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
        _ < (P.natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt⟩

/-- A `degreeLT` sum of a function of `AdjoinRoot.mk P a.1` is a sum over `AdjoinRoot P`. -/
theorem sum_degreeLT_adjoinRoot (P : (ZMod 2)[X]) (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    [Fintype (AdjoinRoot P)] (f : AdjoinRoot P → ℤ) :
    (∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree, f (AdjoinRoot.mk P a.1)) =
      ∑ z : AdjoinRoot P, f z := by
  refine Finset.sum_bij
    (fun (a : Polynomial.degreeLT (ZMod 2) P.natDegree) _ => AdjoinRoot.mk P a.1)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => (degreeLTEquivAdjoinRoot P hP h1).injective h)
    (fun b _ => by
      obtain ⟨a, ha⟩ := (degreeLTEquivAdjoinRoot P hP h1).surjective b
      exact ⟨a, Finset.mem_univ a, ha⟩)
    (fun _ _ => rfl)

/-! ## 5. The local sign as a function on `AdjoinRoot P × AdjoinRoot P` -/

/-- The local sign, expressed directly on the residue field `AdjoinRoot P`. -/
noncomputable def chiPfield (P F₁ h₀ : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (a b : AdjoinRoot P) : ℤ :=
  let σ := Char2Chowla.Part17b.sigmaRoot P
  let D := Char2Chowla.Part17b.dLocal P F₁
  let η := Char2Chowla.Part17b.etaLocal P h₀
  let h₁ := AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀)
  let x := a + σ ^ 2 * b
  if x = 0 ∨ x + η = 0 then 0
  else Char2Chowla.Part2.signZ2
    (Char2Chowla.Part17b.trE P hP ((b + σ * D) ^ 3 / (D ^ 2 * x)) +
      Char2Chowla.Part17b.trE P hP ((b + h₁ + σ * D) ^ 3 / (D ^ 2 * (x + η))))

/-- `chiPaux` is `chiPfield` evaluated at the residues. -/
theorem chiPaux_eq_chiPfield (P F₁ h₀ A B : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    chiPaux P F₁ h₀ A B hP =
      chiPfield P F₁ h₀ hP (AdjoinRoot.mk P A) (AdjoinRoot.mk P B) := by
  simp only [chiPaux, chiPfield, localPhiSimple, map_add, Char2Chowla.Part17b.etaLocal]
  by_cases hc : (AdjoinRoot.mk P A + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P B = 0 ∨
      (AdjoinRoot.mk P A + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P B) +
        (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀) +
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
            AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀)) = 0)
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    congr 1
    refine congrArg₂ (· + ·) rfl ?_
    apply congrArg (Char2Chowla.Part17b.trE P hP)
    have hb : (Char2Chowla.Part17b.dLocal P F₁) ^ 2 *
        ((AdjoinRoot.mk P) A + (AdjoinRoot.mk P) (Char2Chowla.Part5.split0 h₀) +
          Char2Chowla.Part17b.sigmaRoot P ^ 2 *
            ((AdjoinRoot.mk P) B + (AdjoinRoot.mk P) (Char2Chowla.Part5.split1 h₀))) =
        (Char2Chowla.Part17b.dLocal P F₁) ^ 2 *
        ((AdjoinRoot.mk P) A + Char2Chowla.Part17b.sigmaRoot P ^ 2 * (AdjoinRoot.mk P) B +
          ((AdjoinRoot.mk P) (Char2Chowla.Part5.split0 h₀) +
            Char2Chowla.Part17b.sigmaRoot P ^ 2 *
              (AdjoinRoot.mk P) (Char2Chowla.Part5.split1 h₀))) := by ring
    rw [hb]

/-! ## 6. The involution shear -/

/-- The shear parameter `λ = (split1 h₀) / η`. -/
noncomputable def lamLocal (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀) / Char2Chowla.Part17b.etaLocal P h₀

/-- The `𝔽₂`-linear shear involution `S (a, b) = (a + σ² λ x, b + λ x)`, `x = a + σ² b`. -/
noncomputable def shearS (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot P × AdjoinRoot P → AdjoinRoot P × AdjoinRoot P :=
  fun p =>
    (p.1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * lamLocal P h₀ * (p.1 +
        (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * p.2),
     p.2 + lamLocal P h₀ * (p.1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * p.2))

/-- The adjoint shear `Sᵀ`. -/
noncomputable def shearT (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot P × AdjoinRoot P → AdjoinRoot P × AdjoinRoot P :=
  fun q =>
    (q.1 * (1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * lamLocal P h₀) + q.2 * lamLocal P h₀,
     q.1 * (Char2Chowla.Part17b.sigmaRoot P) ^ 4 * lamLocal P h₀ +
       q.2 * (1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * lamLocal P h₀))

/-- `S` preserves `x = a + σ² b`. -/
theorem shearS_fst_add (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (a b : AdjoinRoot P) :
    (shearS P h₀ (a, b)).1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * (shearS P h₀ (a, b)).2 =
      a + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * b := by
  dsimp only [shearS]
  have h2 : (2 : AdjoinRoot P) = 0 := by exact_mod_cast CharP.cast_eq_zero (AdjoinRoot P) 2
  linear_combination (a + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * b) *
    ((Char2Chowla.Part17b.sigmaRoot P) ^ 2 * lamLocal P h₀) * h2

/-- `S` is an involution. -/
theorem shearS_involutive (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (p : AdjoinRoot P × AdjoinRoot P) :
    shearS P h₀ (shearS P h₀ p) = p := by
  have h2 : (2 : AdjoinRoot P) = 0 := by exact_mod_cast CharP.cast_eq_zero (AdjoinRoot P) 2
  rcases p with ⟨a, b⟩
  set σ := Char2Chowla.Part17b.sigmaRoot P
  set lam := lamLocal P h₀
  have hx : (shearS P h₀ (a, b)).1 + σ ^ 2 * (shearS P h₀ (a, b)).2 = a + σ ^ 2 * b :=
    shearS_fst_add P h₀ a b
  ext
  · dsimp only [shearS] at hx ⊢
    linear_combination (σ ^ 2 * lam) * hx + (a + σ ^ 2 * b) * σ ^ 2 * lam * h2
  · dsimp only [shearS] at hx ⊢
    linear_combination lam * hx + (a + σ ^ 2 * b) * lam * h2

/-- `S` as an equivalence. -/
noncomputable def shearSEquiv (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot P × AdjoinRoot P ≃ AdjoinRoot P × AdjoinRoot P where
  toFun := shearS P h₀
  invFun := shearS P h₀
  left_inv := shearS_involutive P h₀
  right_inv := shearS_involutive P h₀

/-- `Sᵀ` is an involution. -/
theorem shearT_involutive (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (q : AdjoinRoot P × AdjoinRoot P) :
    shearT P h₀ (shearT P h₀ q) = q := by
  have h2 : (2 : AdjoinRoot P) = 0 := by exact_mod_cast CharP.cast_eq_zero (AdjoinRoot P) 2
  rcases q with ⟨u, v⟩
  set σ := Char2Chowla.Part17b.sigmaRoot P
  set lam := lamLocal P h₀
  ext
  · dsimp only [shearT]
    linear_combination (u * σ ^ 2 * lam + v * lam) * (1 + σ ^ 2 * lam) * h2
  · dsimp only [shearT]
    linear_combination σ ^ 2 * lam * (1 + σ ^ 2 * lam) * (u * σ ^ 2 + v) * h2


open Polynomial Finset

lemma char2_sub_eq_add (a b : (ZMod 2)[X]) : a - b = a + b := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

/-! ## S1. Characteristic-2 integration by parts -/

theorem resInf_mul_deriv_sq_eq_resInf_deriv (g P : (ZMod 2)[X]) (hP : P.Monic)
    (h1 : 1 ≤ P.natDegree) :
    Char2Chowla.Part11.resInf (g * Polynomial.derivative P) (P ^ 2) =
      Char2Chowla.Part11.resInf (Polynomial.derivative g) P := by
  have hP2m : (P ^ 2).Monic := hP.pow 2
  have hdeg2 : (P ^ 2).natDegree = 2 * P.natDegree := hP.natDegree_pow 2
  have h12 : 1 ≤ (P ^ 2).natDegree := by omega
  have hzero : Char2Chowla.Part11.resInf (Polynomial.derivative (g * P)) (P ^ 2) = 0 := by
    set r := (g * P) %ₘ P ^ 2
    set q := (g * P) /ₘ P ^ 2
    have hsplit : g * P = r + P ^ 2 * q := (modByMonic_add_div (g * P) (P ^ 2)).symm
    have hder : Polynomial.derivative (g * P) =
        Polynomial.derivative r + P ^ 2 * Polynomial.derivative q := by
      rw [hsplit, derivative_add, derivative_mul, Char2Chowla.Part2.char2_deriv_sq,
        zero_mul, zero_add]
    have hr : r.natDegree < (P ^ 2).natDegree :=
      Polynomial.natDegree_modByMonic_lt (g * P) hP2m
        (Char2Chowla.Part11.ne_one_of_one_le_natDegree h12)
    have hrd : Char2Chowla.Part11.resInf (Polynomial.derivative r) (P ^ 2) = 0 := by
      refine Char2Chowla.Part11.resInf_eq_zero_of_natDegree_add_two_le hP2m ?_
      have := Polynomial.natDegree_derivative_le r
      omega
    have hqd : Char2Chowla.Part11.resInf (P ^ 2 * Polynomial.derivative q) (P ^ 2) = 0 :=
      Char2Chowla.Part17b.resInf_eq_zero_of_dvd hP2m h12 ⟨Polynomial.derivative q, rfl⟩
    rw [hder, Char2Chowla.Part11.resInf_add, hrd, hqd, add_zero]
  have hkey : g * Polynomial.derivative P =
      Polynomial.derivative (g * P) + Polynomial.derivative g * P := by
    rw [derivative_mul]
    calc g * Polynomial.derivative P
        = g * Polynomial.derivative P +
            (Polynomial.derivative g * P + Polynomial.derivative g * P) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
      _ = Polynomial.derivative g * P + g * Polynomial.derivative P +
            Polynomial.derivative g * P := by ring
  rw [hkey, Char2Chowla.Part11.resInf_add, hzero, zero_add]
  have hsq : P ^ 2 = P * P := sq P
  rw [hsq]
  exact Char2Chowla.Part17b.resInf_mul_right hP hP h1 h1 (Polynomial.derivative g)

/-! ## S2. The second derivative vanishes in characteristic 2 -/

theorem derivative_derivative_zmod2 (p : (ZMod 2)[X]) : p.derivative.derivative = 0 := by
  ext n
  rw [coeff_derivative, coeff_derivative, coeff_zero]
  have h2 : ((n + 1) * (n + 2) : ZMod 2) = 0 := by
    obtain ⟨c, hc⟩ := (Nat.even_mul_succ_self (n + 1)).two_dvd
    have hc' : ((n + 1) * (n + 2) : ℕ) = 2 * c := hc
    have hcast : ((n + 1) * (n + 2) : ZMod 2) = (((n + 1) * (n + 2) : ℕ) : ZMod 2) := by
      push_cast; rfl
    rw [hcast, hc', Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul]
  have hkey : p.coeff (n + 1 + 1) * (((n + 1 : ℕ) : ZMod 2) + 1) * ((n : ZMod 2) + 1) =
      p.coeff (n + 2) * ((n + 1) * (n + 2) : ZMod 2) := by push_cast; ring
  rw [hkey, h2, mul_zero]

/-! ## S3. The residue at `P` and at `P ^ 2` as residue traces -/

theorem resInf_eq_trE {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    [Fact (Irreducible P)] (hd : AdjoinRoot.mk P (Polynomial.derivative P) ≠ 0)
    (M : (ZMod 2)[X]) :
    Char2Chowla.Part11.resInf M P =
      Char2Chowla.Part17b.trE P hP
        (AdjoinRoot.mk P M / AdjoinRoot.mk P (Polynomial.derivative P)) := by
  have hIrr : Irreducible P := Fact.out
  set z := AdjoinRoot.mk P M / AdjoinRoot.mk P (Polynomial.derivative P)
  obtain ⟨r, hr⟩ : ∃ r : (ZMod 2)[X], z = AdjoinRoot.mk P r :=
    AdjoinRoot.induction_on P z (fun r => ⟨r, rfl⟩)
  rw [hr, Char2Chowla.Part17b.trE_mk hP h1 r]
  have hmul : AdjoinRoot.mk P (Polynomial.derivative P * r) = AdjoinRoot.mk P M := by
    rw [map_mul, ← hr]
    dsimp only [z]
    exact mul_div_cancel₀ (AdjoinRoot.mk P M) hd
  have hdvd : P ∣ Polynomial.derivative P * r - M := AdjoinRoot.mk_eq_mk.mp hmul
  exact (Char2Chowla.Part17b.resInf_eq_of_dvd_sub hP h1 hdvd).symm

theorem resInf_sq_eq_trE {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    [Fact (Irreducible P)] (hd : AdjoinRoot.mk P (Polynomial.derivative P) ≠ 0)
    (M : (ZMod 2)[X]) :
    Char2Chowla.Part11.resInf M (P ^ 2) =
      Char2Chowla.Part17b.trE P hP
        (AdjoinRoot.mk P (Polynomial.derivative M) /
          (AdjoinRoot.mk P (Polynomial.derivative P)) ^ 2) := by
  have hIrr : Irreducible P := Fact.out
  have hP2m : (P ^ 2).Monic := hP.pow 2
  have hdeg2 : (P ^ 2).natDegree = 2 * P.natDegree := hP.natDegree_pow 2
  have h12 : 1 ≤ (P ^ 2).natDegree := by omega
  have hP0 : Polynomial.derivative P ≠ 0 := by
    intro h0
    exact hd (by rw [h0, map_zero])
  have hPdeg : (Polynomial.derivative P).natDegree < P.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  have hndvd : ¬ (P ∣ Polynomial.derivative P) := by
    rintro ⟨t, ht⟩
    by_cases ht0 : t = 0
    · exact hP0 (by rw [ht, ht0, mul_zero])
    · have := Polynomial.natDegree_mul hP.ne_zero ht0
      rw [← ht] at this
      omega
  have hcop1 : IsCoprime (Polynomial.derivative P) P :=
    ((hIrr.isRelPrime_iff_not_dvd).mpr hndvd).isCoprime.symm
  have hcop : IsCoprime (Polynomial.derivative P) (P ^ 2) := hcop1.pow_right (n := 2)
  obtain ⟨x, y, hxy⟩ := hcop
  have hz : x * Polynomial.derivative P + 1 + y * P ^ 2 = 0 := by
    have hrew : x * Polynomial.derivative P + 1 + y * P ^ 2 =
        (x * Polynomial.derivative P + y * P ^ 2) + 1 := by ring
    rw [hrew, hxy, CharTwo.add_self_eq_zero]
  have h2' : x * Polynomial.derivative P + 1 = y * P ^ 2 := by
    calc x * Polynomial.derivative P + 1
        = (x * Polynomial.derivative P + 1) + (y * P ^ 2 + y * P ^ 2) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (x * Polynomial.derivative P + 1 + y * P ^ 2) + y * P ^ 2 := by ring
      _ = 0 + y * P ^ 2 := by rw [hz]
      _ = y * P ^ 2 := zero_add _
  have hg : P ^ 2 ∣ (x * M) * Polynomial.derivative P - M := by
    refine ⟨M * y, ?_⟩
    calc (x * M) * Polynomial.derivative P - M
        = M * (x * Polynomial.derivative P + 1) := by rw [char2_sub_eq_add]; ring
      _ = M * (y * P ^ 2) := by rw [h2']
      _ = P ^ 2 * (M * y) := by ring
  have hres : Char2Chowla.Part11.resInf M (P ^ 2) =
      Char2Chowla.Part11.resInf ((x * M) * Polynomial.derivative P) (P ^ 2) :=
    (Char2Chowla.Part17b.resInf_eq_of_dvd_sub hP2m h12 hg).symm
  have hres2 : Char2Chowla.Part11.resInf ((x * M) * Polynomial.derivative P) (P ^ 2) =
      Char2Chowla.Part11.resInf (Polynomial.derivative (x * M)) P :=
    resInf_mul_deriv_sq_eq_resInf_deriv (x * M) P hP h1
  have hres3 : Char2Chowla.Part11.resInf (Polynomial.derivative (x * M)) P =
      Char2Chowla.Part17b.trE P hP
        (AdjoinRoot.mk P (Polynomial.derivative (x * M)) /
          AdjoinRoot.mk P (Polynomial.derivative P)) :=
    resInf_eq_trE hP h1 hd (Polynomial.derivative (x * M))
  obtain ⟨j, hj⟩ := hg
  have hj' : (x * M) * Polynomial.derivative P + M = P ^ 2 * j := by
    rw [char2_sub_eq_add] at hj
    exact hj
  have hM : M = (x * M) * Polynomial.derivative P + P ^ 2 * j := by
    calc M = M + ((x * M) * Polynomial.derivative P + (x * M) * Polynomial.derivative P) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
      _ = ((x * M) * Polynomial.derivative P + M) + (x * M) * Polynomial.derivative P := by ring
      _ = P ^ 2 * j + (x * M) * Polynomial.derivative P := by rw [hj']
      _ = (x * M) * Polynomial.derivative P + P ^ 2 * j := by ring
  have hd1 : Polynomial.derivative ((x * M) * Polynomial.derivative P) =
      Polynomial.derivative (x * M) * Polynomial.derivative P := by
    rw [derivative_mul, derivative_derivative_zmod2, mul_zero, add_zero]
  have hd2 : Polynomial.derivative (P ^ 2 * j) = P ^ 2 * Polynomial.derivative j := by
    rw [derivative_mul, Char2Chowla.Part2.char2_deriv_sq, zero_mul, zero_add]
  have hMd : Polynomial.derivative M =
      Polynomial.derivative (x * M) * Polynomial.derivative P +
        P ^ 2 * Polynomial.derivative j := by
    conv_lhs => rw [hM]
    rw [derivative_add, hd1, hd2]
  have hz2 : AdjoinRoot.mk P (P ^ 2 * Polynomial.derivative j) = 0 := by
    have hrew : P ^ 2 * Polynomial.derivative j = P * (P * Polynomial.derivative j) := by ring
    rw [hrew, map_mul (AdjoinRoot.mk P), AdjoinRoot.mk_self, zero_mul]
  have hmk : AdjoinRoot.mk P (Polynomial.derivative M) =
      AdjoinRoot.mk P (Polynomial.derivative (x * M)) *
        AdjoinRoot.mk P (Polynomial.derivative P) := by
    rw [hMd]
    have hadd : AdjoinRoot.mk P (Polynomial.derivative (x * M) * Polynomial.derivative P +
        P ^ 2 * Polynomial.derivative j) =
        AdjoinRoot.mk P (Polynomial.derivative (x * M) * Polynomial.derivative P) +
          AdjoinRoot.mk P (P ^ 2 * Polynomial.derivative j) := map_add (AdjoinRoot.mk P) _ _
    have hmul : AdjoinRoot.mk P (Polynomial.derivative (x * M) * Polynomial.derivative P) =
        AdjoinRoot.mk P (Polynomial.derivative (x * M)) *
          AdjoinRoot.mk P (Polynomial.derivative P) := map_mul (AdjoinRoot.mk P) _ _
    rw [hadd, hmul, hz2, add_zero]
  set u := AdjoinRoot.mk P (Polynomial.derivative (x * M))
  set w := AdjoinRoot.mk P (Polynomial.derivative P)
  have hw : w ≠ 0 := hd
  have hfield : u / w = (u * w) / w ^ 2 := by
    rw [sq, mul_div_mul_right _ _ hw]
  rw [hres, hres2, hres3]
  change Char2Chowla.Part17b.trE P hP (u / w) =
    Char2Chowla.Part17b.trE P hP (AdjoinRoot.mk P (Polynomial.derivative M) / w ^ 2)
  rw [hfield, hmk]

/-! ## S4. The squarefreeness criterion -/

theorem squarefree_frob_iff_isCoprime (F₀ F₁ : (ZMod 2)[X]) :
    Squarefree (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) ↔ IsCoprime F₀ F₁ :=
  Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime F₀ F₁

theorem muZMod2_frob_eq_zero_of_not_isCoprime (F₀ F₁ : (ZMod 2)[X])
    (h : ¬ IsCoprime F₀ F₁) :
    Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) = 0 :=
  Char2Chowla.Part5.mu_of_not_squarefree _
    (mt (squarefree_frob_iff_isCoprime F₀ F₁).mp h)


/-! ## S5. The general-shift involution shear -/

/-- The `a`-coefficient of the affine phase produced by the shear. -/
noncomputable def shearAlpha (P F₁ h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  lamLocal P h₀ ^ 3 * Char2Chowla.Part17b.etaLocal P h₀ /
    (Char2Chowla.Part17b.dLocal P F₁) ^ 2

/-- The `b`-coefficient of the affine phase produced by the shear. -/
noncomputable def shearBeta (P F₁ h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  (lamLocal P h₀ ^ 2 * Char2Chowla.Part17b.etaLocal P h₀ +
    lamLocal P h₀ ^ 3 * Char2Chowla.Part17b.etaLocal P h₀ *
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2) /
    (Char2Chowla.Part17b.dLocal P F₁) ^ 2

/-- The constant term of the affine phase produced by the shear. -/
noncomputable def shearGamma (P F₁ h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  (lamLocal P h₀ ^ 2 * Char2Chowla.Part17b.etaLocal P h₀ *
      Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P F₁ +
    lamLocal P h₀ ^ 3 * (Char2Chowla.Part17b.etaLocal P h₀) ^ 2) /
    (Char2Chowla.Part17b.dLocal P F₁) ^ 2

/-- The shear does not change the linear form `x = a + σ² b`; consequently
`Part17b.chiLocal` evaluated at `shearS (a, b)` is `Part2.localChi` with `x` unchanged and
`b` replaced by `b + λ x`. -/
theorem chiLocal_shearS (P F₁ h₀ : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (a b : AdjoinRoot P) :
    Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (shearS P h₀ (a, b)) =
      if a + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * b = 0 ∨
          a + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * b =
            Char2Chowla.Part17b.etaLocal P h₀ then 0
      else Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
        (Char2Chowla.Part17b.etaLocal P h₀ *
          (b + lamLocal P h₀ * (a + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * b) +
            Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P F₁) ^ 3 /
          ((Char2Chowla.Part17b.dLocal P F₁) ^ 2 *
            (a + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * b) *
            (a + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * b +
              Char2Chowla.Part17b.etaLocal P h₀)))) := by
  rw [Char2Chowla.Part17b.chiLocal, Char2Chowla.Part2.localChi]
  rw [shearS_fst_add P h₀ a b]
  rfl

/-- **The general-shift shear identity.**  For `P ∤ h₀` and `P ∥ F₁`, the general-shift local
sign `chiPfield` equals `Part17b.chiLocal` precomposed with the involution `shearS`, times an
explicit affine character `(-1)^{trE (α a + β b + γ)}`. -/
theorem chiPfield_eq_shear (P F₁ h₀ : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (a b : AdjoinRoot P) :
    chiPfield P F₁ h₀ hP a b =
      Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
        (shearAlpha P F₁ h₀ * a + shearBeta P F₁ h₀ * b + shearGamma P F₁ h₀)) *
        Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (shearS P h₀ (a, b)) := by
  set σ := Char2Chowla.Part17b.sigmaRoot P
  set D := Char2Chowla.Part17b.dLocal P F₁
  set η := Char2Chowla.Part17b.etaLocal P h₀
  set lam := lamLocal P h₀
  set h1 := AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀)
  set x := a + σ ^ 2 * b
  set y0 := b + lam * x + σ * D
  have hη : η ≠ 0 := Char2Chowla.Part17b.etaLocal_ne_zero P h₀ hh0
  have hD : D ≠ 0 := Char2Chowla.Part17b.dLocal_ne_zero P F₁ hP1 hP2
  have hlam : lam * η = h1 := by
    dsimp only [lam, lamLocal, h1]
    exact div_mul_cancel₀ _ hη
  rw [chiLocal_shearS P F₁ h₀ hP a b]
  unfold chiPfield
  dsimp only
  change (if x = 0 ∨ x + η = 0 then (0 : ℤ)
      else Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
        ((b + σ * D) ^ 3 / (D ^ 2 * x)) +
        Char2Chowla.Part17b.trE P hP ((b + h1 + σ * D) ^ 3 / (D ^ 2 * (x + η))))) =
    Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
      (shearAlpha P F₁ h₀ * a + shearBeta P F₁ h₀ * b + shearGamma P F₁ h₀)) *
      (if x = 0 ∨ x = η then 0
       else Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
        (η * y0 ^ 3 / (D ^ 2 * x * (x + η)))))
  by_cases hz : x = 0 ∨ x + η = 0
  · have hz' : x = 0 ∨ x = η := by
      rcases hz with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ((Char2Chowla.Part17b.add_eq_zero_iff_eq x η).mp h0)
    simp only [hz, hz', ↓reduceIte, mul_zero]
  · have hx0 : x ≠ 0 := fun h => hz (Or.inl h)
    have hxη : x + η ≠ 0 := fun h => hz (Or.inr h)
    have hz' : ¬ (x = 0 ∨ x = η) := by
      rintro (h0 | h0)
      · exact hx0 h0
      · exact hxη ((Char2Chowla.Part17b.add_eq_zero_iff_eq x η).mpr h0)
    simp only [hz, hz', ↓reduceIte]
    have hshear := Char2Chowla.Part4.char2_general_shift_shear_cancel x η y0 lam hx0 hxη
    have hy1 : y0 + lam * x = b + σ * D := by
      calc y0 + lam * x = b + σ * D + (lam * x + lam * x) := by dsimp only [y0]; ring
        _ = b + σ * D + 0 := by rw [CharTwo.add_self_eq_zero]
        _ = b + σ * D := add_zero _
    have hy2 : y0 + lam * (x + η) = b + h1 + σ * D := by
      calc y0 + lam * (x + η)
          = b + σ * D + (lam * x + lam * x) + lam * η := by dsimp only [y0]; ring
        _ = b + σ * D + 0 + h1 := by rw [CharTwo.add_self_eq_zero, hlam]
        _ = b + h1 + σ * D := by ring
    rw [hy1, hy2] at hshear
    have hshear' : ((b + σ * D) ^ 3 / x + (b + h1 + σ * D) ^ 3 / (x + η)) / D ^ 2 =
        (η * y0 ^ 3 / (x * (x + η)) + lam ^ 2 * η * y0 + lam ^ 3 * η ^ 2) / D ^ 2 := by
      rw [hshear]
    have hnum : lam ^ 3 * η * a + (lam ^ 2 * η + lam ^ 3 * η * σ ^ 2) * b +
        (lam ^ 2 * η * σ * D + lam ^ 3 * η ^ 2) = lam ^ 2 * η * y0 + lam ^ 3 * η ^ 2 := by
      dsimp only [y0, x]
      ring
    have hphase : shearAlpha P F₁ h₀ * a + shearBeta P F₁ h₀ * b + shearGamma P F₁ h₀ =
        (lam ^ 2 * η * y0 + lam ^ 3 * η ^ 2) / D ^ 2 := by
      calc shearAlpha P F₁ h₀ * a + shearBeta P F₁ h₀ * b + shearGamma P F₁ h₀
          = (lam ^ 3 * η * a + (lam ^ 2 * η + lam ^ 3 * η * σ ^ 2) * b +
              (lam ^ 2 * η * σ * D + lam ^ 3 * η ^ 2)) / D ^ 2 := by
            dsimp only [shearAlpha, shearBeta, shearGamma, lam, η, σ, D]
            simp only [div_eq_mul_inv]
            ring
        _ = (lam ^ 2 * η * y0 + lam ^ 3 * η ^ 2) / D ^ 2 := by rw [hnum]
    have hT : (b + σ * D) ^ 3 / (D ^ 2 * x) + (b + h1 + σ * D) ^ 3 / (D ^ 2 * (x + η)) =
        η * y0 ^ 3 / (D ^ 2 * x * (x + η)) +
          (shearAlpha P F₁ h₀ * a + shearBeta P F₁ h₀ * b + shearGamma P F₁ h₀) := by
      rw [hphase]
      calc (b + σ * D) ^ 3 / (D ^ 2 * x) + (b + h1 + σ * D) ^ 3 / (D ^ 2 * (x + η))
          = ((b + σ * D) ^ 3 / x + (b + h1 + σ * D) ^ 3 / (x + η)) / D ^ 2 := by
              simp only [div_eq_mul_inv, mul_inv]
              ring
        _ = (η * y0 ^ 3 / (x * (x + η)) + lam ^ 2 * η * y0 + lam ^ 3 * η ^ 2) / D ^ 2 :=
              hshear'
        _ = η * y0 ^ 3 / (D ^ 2 * x * (x + η)) +
              (lam ^ 2 * η * y0 + lam ^ 3 * η ^ 2) / D ^ 2 := by
              simp only [div_eq_mul_inv, mul_inv]
              ring
    have htr : Char2Chowla.Part17b.trE P hP
          ((b + σ * D) ^ 3 / (D ^ 2 * x)) +
        Char2Chowla.Part17b.trE P hP ((b + h1 + σ * D) ^ 3 / (D ^ 2 * (x + η))) =
        Char2Chowla.Part17b.trE P hP
          (shearAlpha P F₁ h₀ * a + shearBeta P F₁ h₀ * b + shearGamma P F₁ h₀) +
        Char2Chowla.Part17b.trE P hP (η * y0 ^ 3 / (D ^ 2 * x * (x + η))) := by
      rw [← map_add (Char2Chowla.Part17b.trE P hP), ← map_add (Char2Chowla.Part17b.trE P hP),
        hT, add_comm]
    rw [htr, Char2Chowla.Part2.signZ2_add]

/-! ## S6. The 2D Walsh transform of the general-shift local sign -/

theorem sum_double_eq_sum_prod {E : Type*} [Fintype E] {M : Type*} [AddCommMonoid M]
    (f : E → E → M) : (∑ b : E, ∑ a : E, f a b) = ∑ p : E × E, f p.1 p.2 := by
  rw [Fintype.sum_prod_type_right (fun p : E × E => f p.1 p.2)]

theorem sum_double_equiv {E : Type*} [Fintype E] {M : Type*} [AddCommMonoid M]
    (e : E × E ≃ E × E) (f g : E → E → M)
    (h : ∀ a b, f a b = g (e (a, b)).1 (e (a, b)).2) :
    (∑ b : E, ∑ a : E, f a b) = ∑ b : E, ∑ a : E, g a b := by
  rw [sum_double_eq_sum_prod f, sum_double_eq_sum_prod g]
  exact Fintype.sum_equiv e (fun p => f p.1 p.2) (fun q => g q.1 q.2) (fun p => h p.1 p.2)

/-- The 2D Walsh–Hadamard transform of `chiPfield`. -/
noncomputable def walshChiPfield (P F₁ h₀ : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (u v : AdjoinRoot P) : ℤ :=
  ∑ b : AdjoinRoot P, ∑ a : AdjoinRoot P,
    chiPfield P F₁ h₀ hP a b *
      Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (u * a + v * b))

/-- The adjoint relation: pairing `(u, v)` with `shearS (a, b)` is pairing `shearT (u, v)`
with `(a, b)`. -/
theorem shearS_adjoint (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (u v a b : AdjoinRoot P) :
    u * (shearS P h₀ (a, b)).1 + v * (shearS P h₀ (a, b)).2 =
      (shearT P h₀ (u, v)).1 * a + (shearT P h₀ (u, v)).2 * b := by
  dsimp only [shearS, shearT]
  ring

/-- `shearT` as an equivalence. -/
noncomputable def shearTEquiv (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot P × AdjoinRoot P ≃ AdjoinRoot P × AdjoinRoot P where
  toFun := shearT P h₀
  invFun := shearT P h₀
  left_inv := shearT_involutive P h₀
  right_inv := shearT_involutive P h₀

/-- The frequency reindexing `(u, v) ↦ shearT (u + α, v + β)`. -/
noncomputable def shearTShiftEquiv (P F₁ h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot P × AdjoinRoot P ≃ AdjoinRoot P × AdjoinRoot P :=
  (Equiv.prodCongr (Equiv.addRight (shearAlpha P F₁ h₀))
    (Equiv.addRight (shearBeta P F₁ h₀))).trans (shearTEquiv P h₀)

/-- **The Walsh transform of the general-shift local sign is the local Walsh transform,
reindexed along the adjoint involution.** -/
theorem walshChiPfield_eq (P F₁ h₀ : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (u v : AdjoinRoot P) :
    walshChiPfield P F₁ h₀ hP u v =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17b.trE P hP (shearGamma P F₁ h₀)) *
        Char2Chowla.Part17b.walshChiLocal P hP F₁ h₀
          (shearT P h₀ (u + shearAlpha P F₁ h₀, v + shearBeta P F₁ h₀)) := by
  set α := shearAlpha P F₁ h₀
  set β := shearBeta P F₁ h₀
  set γ := shearGamma P F₁ h₀
  set S := shearS P h₀
  have hterm : ∀ a b : AdjoinRoot P,
      chiPfield P F₁ h₀ hP a b *
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (u * a + v * b)) =
      Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP γ) *
        (Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (S (a, b)) *
          Char2Chowla.Part2.signZ2
            (Char2Chowla.Part17b.trE P hP ((u + α) * a + (v + β) * b))) := by
    intro a b
    rw [chiPfield_eq_shear P F₁ h₀ hP hh0 hP1 hP2 a b]
    have hmul : Char2Chowla.Part2.signZ2
          (Char2Chowla.Part17b.trE P hP (α * a + β * b + γ)) *
        Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (S (a, b)) *
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (u * a + v * b)) =
        Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (S (a, b)) *
          (Char2Chowla.Part2.signZ2
              (Char2Chowla.Part17b.trE P hP (α * a + β * b + γ)) *
            Char2Chowla.Part2.signZ2
              (Char2Chowla.Part17b.trE P hP (u * a + v * b))) := by ring
    rw [hmul, ← Char2Chowla.Part2.signZ2_add, ← map_add (Char2Chowla.Part17b.trE P hP)]
    have hlin : α * a + β * b + γ + (u * a + v * b) =
        γ + ((u + α) * a + (v + β) * b) := by ring
    rw [hlin, map_add (Char2Chowla.Part17b.trE P hP), Char2Chowla.Part2.signZ2_add]
    ring
  unfold walshChiPfield
  have h1 : (∑ b : AdjoinRoot P, ∑ a : AdjoinRoot P,
      chiPfield P F₁ h₀ hP a b *
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (u * a + v * b))) =
      ∑ b : AdjoinRoot P, ∑ a : AdjoinRoot P,
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP γ) *
          (Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (S (a, b)) *
            Char2Chowla.Part2.signZ2
              (Char2Chowla.Part17b.trE P hP ((u + α) * a + (v + β) * b))) :=
    Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => hterm a b))
  rw [h1]
  have h2 : (∑ b : AdjoinRoot P, ∑ a : AdjoinRoot P,
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP γ) *
          (Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (S (a, b)) *
            Char2Chowla.Part2.signZ2
              (Char2Chowla.Part17b.trE P hP ((u + α) * a + (v + β) * b)))) =
      Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP γ) *
        ∑ b : AdjoinRoot P, ∑ a : AdjoinRoot P,
          Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (S (a, b)) *
            Char2Chowla.Part2.signZ2
              (Char2Chowla.Part17b.trE P hP ((u + α) * a + (v + β) * b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
  rw [h2]
  congr 1
  refine sum_double_equiv (shearSEquiv P h₀)
    (fun a b : AdjoinRoot P => Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (S (a, b)) *
      Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP ((u + α) * a + (v + β) * b)))
    (fun a b : AdjoinRoot P => Char2Chowla.Part17b.chiLocal P hP F₁ h₀ (a, b) *
      Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
        ((shearT P h₀ (u + α, v + β)).1 * a + (shearT P h₀ (u + α, v + β)).2 * b)))
    (fun a b => ?_)
  dsimp only [shearSEquiv, Equiv.coe_fn_mk]
  have hq : (u + α) * a + (v + β) * b =
      (shearT P h₀ (u + α, v + β)).1 * (S (a, b)).1 +
        (shearT P h₀ (u + α, v + β)).2 * (S (a, b)).2 := by
    rw [← shearS_adjoint P h₀ (u + α) (v + β) (S (a, b)).1 (S (a, b)).2]
    have hinv : shearS P h₀ (shearS P h₀ (a, b)) = (a, b) := shearS_involutive P h₀ (a, b)
    rw [hinv]
  rw [hq]

/-- **The uniform `L^∞` bound for the general-shift local Walsh transform.** -/
theorem walshChiPfield_abs_le (P F₁ h₀ : (ZMod 2)[X]) (hP : P.Monic) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (u v : AdjoinRoot P) :
    |walshChiPfield P F₁ h₀ hP u v| ≤ 4 * (Fintype.card (AdjoinRoot P) : ℤ) := by
  rw [walshChiPfield_eq P F₁ h₀ hP hh0 hP1 hP2 u v, abs_mul,
    Char2Chowla.Part2.abs_signZ2, one_mul]
  exact Char2Chowla.Part17b.double_frob_simple_prime_local_linf hP hIrr hP1 hP2 hh0 _ _

/-- **The `L¹ ≤ 2/3` bound for the general-shift local Walsh transform.** -/
theorem walshChiPfield_l1_two_thirds (P F₁ h₀ : (ZMod 2)[X]) (hP : P.Monic)
    (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) :
    (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|walshChiPfield P F₁ h₀ hP p.1 p.2| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (2 / 3 : ℝ) := by
  have hsum : (∑ p : AdjoinRoot P × AdjoinRoot P,
      |walshChiPfield P F₁ h₀ hP p.1 p.2|) =
      ∑ p : AdjoinRoot P × AdjoinRoot P,
        |Char2Chowla.Part17b.walshChiLocal P hP F₁ h₀ p| := by
    refine Fintype.sum_equiv (shearTShiftEquiv P F₁ h₀) _ _ (fun p => ?_)
    have heq : shearTShiftEquiv P F₁ h₀ p =
        shearT P h₀ (p.1 + shearAlpha P F₁ h₀, p.2 + shearBeta P F₁ h₀) := rfl
    rw [heq, walshChiPfield_eq P F₁ h₀ hP hh0 hP1 hP2 p.1 p.2, abs_mul,
      Char2Chowla.Part2.abs_signZ2, one_mul]
  have hcast : (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|walshChiPfield P F₁ h₀ hP p.1 p.2| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 =
      (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|Char2Chowla.Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ) /
          (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 := by
    have hdiv : (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|walshChiPfield P F₁ h₀ hP p.1 p.2| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) =
        (∑ p : AdjoinRoot P × AdjoinRoot P,
          (|walshChiPfield P F₁ h₀ hP p.1 p.2| : ℝ)) /
          (Fintype.card (AdjoinRoot P) : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    have hdiv2 : (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|Char2Chowla.Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ) /
          (Fintype.card (AdjoinRoot P) : ℝ)) =
        (∑ p : AdjoinRoot P × AdjoinRoot P,
          (|Char2Chowla.Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ)) /
          (Fintype.card (AdjoinRoot P) : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [hdiv, hdiv2]
    congr 2
    have hcast1 : (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|walshChiPfield P F₁ h₀ hP p.1 p.2| : ℝ)) =
        ((∑ p : AdjoinRoot P × AdjoinRoot P,
          |walshChiPfield P F₁ h₀ hP p.1 p.2| : ℤ) : ℝ) := by
      simp [Int.cast_sum]
    have hcast2 : (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|Char2Chowla.Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ)) =
        ((∑ p : AdjoinRoot P × AdjoinRoot P,
          |Char2Chowla.Part17b.walshChiLocal P hP F₁ h₀ p| : ℤ) : ℝ) := by
      simp [Int.cast_sum]
    rw [hcast1, hcast2, hsum]
  rw [hcast]
  exact Char2Chowla.Part17b.double_frob_simple_prime_local_l1_two_thirds hP hIrr hP1 hP2 hh0

/-! ## S7. The `degreeLT` form of the Walsh sum -/

/-- `chiP` is `chiPfield` evaluated at the residues, with the canonical instances. -/
theorem chiP_eq_chiPfield (F₁ h₀ P A B : (ZMod 2)[X]) (hIrr : Irreducible P) :
    chiP F₁ h₀ P A B =
      @chiPfield P F₁ h₀ (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero) ⟨hIrr⟩
        (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
        (Char2Chowla.Part17b.fintypeAdjoinRoot P
          (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero))
        (AdjoinRoot.mk P A) (AdjoinRoot.mk P B) := by
  unfold chiP
  by_cases h : Irreducible P
  · simp only [h, ↓reduceDIte]
    exact @chiPaux_eq_chiPfield P F₁ h₀ A B
      (Char2Chowla.Part17a.monic_of_ne_zero h.ne_zero) ⟨h⟩
      (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P h)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P
        (Char2Chowla.Part17a.monic_of_ne_zero h.ne_zero))
  · exact absurd hIrr h

/-- The exact `degreeLT` Walsh sum of `chiP`, as a function on `AdjoinRoot P × AdjoinRoot P`. -/
noncomputable def walshChiP (F₁ h₀ P : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (p : AdjoinRoot P × AdjoinRoot P) : ℤ :=
  ∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
    ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
      chiP F₁ h₀ P a.1 b.1 * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
        (p.1 * AdjoinRoot.mk P a.1 + p.2 * AdjoinRoot.mk P b.1))

/-- The `degreeLT` Walsh sum of `chiP` equals the residue-field Walsh transform. -/
theorem walshChiP_eq_walshChiPfield (F₁ h₀ P : (ZMod 2)[X]) (hP : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (p : AdjoinRoot P × AdjoinRoot P) :
    walshChiP F₁ h₀ P hP p = walshChiPfield P F₁ h₀ hP p.1 p.2 := by
  have hinner : ∀ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
      (∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        chiP F₁ h₀ P a.1 b.1 * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
          (p.1 * AdjoinRoot.mk P a.1 + p.2 * AdjoinRoot.mk P b.1))) =
      ∑ a : AdjoinRoot P,
        chiPfield P F₁ h₀ hP a (AdjoinRoot.mk P b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p.1 * a + p.2 * AdjoinRoot.mk P b.1)) := by
    intro b
    have hstep : (∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        chiP F₁ h₀ P a.1 b.1 * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
          (p.1 * AdjoinRoot.mk P a.1 + p.2 * AdjoinRoot.mk P b.1))) =
        ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
          chiPfield P F₁ h₀ hP (AdjoinRoot.mk P a.1) (AdjoinRoot.mk P b.1) *
            Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
              (p.1 * AdjoinRoot.mk P a.1 + p.2 * AdjoinRoot.mk P b.1)) :=
      Finset.sum_congr rfl (fun a _ => by
        rw [chiP_eq_chiPfield F₁ h₀ P a.1 b.1 hIrr]
        rfl)
    rw [hstep, sum_degreeLT_adjoinRoot P hP hdeg
      (fun z => chiPfield P F₁ h₀ hP z (AdjoinRoot.mk P b.1) *
        Char2Chowla.Part2.signZ2
          (Char2Chowla.Part17b.trE P hP (p.1 * z + p.2 * AdjoinRoot.mk P b.1)))]
  unfold walshChiP walshChiPfield
  have houter : (∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        chiP F₁ h₀ P a.1 b.1 * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
          (p.1 * AdjoinRoot.mk P a.1 + p.2 * AdjoinRoot.mk P b.1))) =
      ∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ a : AdjoinRoot P,
          chiPfield P F₁ h₀ hP a (AdjoinRoot.mk P b.1) *
            Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
              (p.1 * a + p.2 * AdjoinRoot.mk P b.1)) :=
    Finset.sum_congr rfl (fun b _ => hinner b)
  rw [houter]
  rw [sum_degreeLT_adjoinRoot P hP hdeg
    (fun z => ∑ a : AdjoinRoot P, chiPfield P F₁ h₀ hP a z *
      Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (p.1 * a + p.2 * z)))]

/-- **The `L^∞ ≤ 4 q` bound for the exact `degreeLT` Walsh sum of `chiP`.** -/
theorem walsh_chiP_abs_le (F₁ h₀ P : (ZMod 2)[X]) (hP : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁))
    (u v : AdjoinRoot P) :
    |walshChiP F₁ h₀ P hP (u, v)| ≤ 4 * (Fintype.card (AdjoinRoot P) : ℤ) := by
  rw [walshChiP_eq_walshChiPfield F₁ h₀ P hP hdeg hIrr (u, v)]
  exact walshChiPfield_abs_le P F₁ h₀ hP hIrr hh0 hP1 hP2 u v

/-- **The `L¹ ≤ 2/3` bound for the exact `degreeLT` Walsh sum of `chiP`.** -/
theorem walsh_chiP_l1_two_thirds (F₁ h₀ P : (ZMod 2)[X]) (hP : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) :
    (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|walshChiP F₁ h₀ P hP p| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (2 / 3 : ℝ) := by
  have hcongr : (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|walshChiP F₁ h₀ P hP p| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) =
      ∑ p : AdjoinRoot P × AdjoinRoot P,
        (|walshChiPfield P F₁ h₀ hP p.1 p.2| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [walshChiP_eq_walshChiPfield F₁ h₀ P hP hdeg hIrr p]
  rw [hcongr]
  exact walshChiPfield_l1_two_thirds P F₁ h₀ hP hIrr hh0 hP1 hP2

/-- The explicit unfolded form of `walsh_chiP_abs_le`, matching the contract's `W`. -/
theorem walsh_chiP_abs_le_explicit (F₁ h₀ P : (ZMod 2)[X]) (hP : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁))
    (u v : AdjoinRoot P) :
    |(∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        chiP F₁ h₀ P a.1 b.1 * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
          (u * AdjoinRoot.mk P a.1 + v * AdjoinRoot.mk P b.1)))| ≤
      4 * (Fintype.card (AdjoinRoot P) : ℤ) :=
  walsh_chiP_abs_le F₁ h₀ P hP hdeg hIrr hh0 hP1 hP2 u v

/-! ## S8. The CRT split of `phiDF` -/

/-- The first Double-Frobenius numerator, of modulus `F₁ ^ 2`. -/
noncomputable def numDF1 (F₁ F₀ W : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X * (Char2Chowla.Part5.split1 F₀) ^ 2 *
    ((Char2Chowla.Part5.split1 F₀) ^ 4 +
      Polynomial.X * (Char2Chowla.Part5.split1 F₁) ^ 4) * W

/-- The second Double-Frobenius numerator, of modulus `F₁`. -/
noncomputable def numDF2 (F₁ F₀ W : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X ^ 2 * (Char2Chowla.Part5.split1 F₁) ^ 2 *
      ((Char2Chowla.Part5.split1 F₀) ^ 4 +
        Polynomial.X * (Char2Chowla.Part5.split1 F₁) ^ 4) * W ^ 2 +
    Polynomial.X * (Char2Chowla.Part5.split1 F₁) ^ 2 *
      (Char2Chowla.Part5.split1 F₀) ^ 2 * W

theorem phiDF_eq_numDF (F₁ F₀ W : (ZMod 2)[X]) :
    phiDF F₁ F₀ W =
      Char2Chowla.Part11.resInf (numDF1 F₁ F₀ W) (F₁ ^ 2) +
        Char2Chowla.Part11.resInf (numDF2 F₁ F₀ W) F₁ := rfl

open Classical in
/-- The Bézout cofactor of `B` with respect to the modulus `A`. -/
noncomputable def bezoutCof (A B : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if h : IsCoprime A B then Classical.choose (Classical.choose_spec h) else 0

theorem bezoutCof_spec (A B : (ZMod 2)[X]) (h : IsCoprime A B) :
    ∃ y : (ZMod 2)[X], bezoutCof A B * B + y * A = 1 := by
  refine ⟨Classical.choose h, ?_⟩
  unfold bezoutCof
  simp only [h, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  calc Classical.choose (Classical.choose_spec h) * B + Classical.choose h * A
      = Classical.choose h * A + Classical.choose (Classical.choose_spec h) * B := by ring
    _ = 1 := hspec

theorem bezoutCof_modByMonic (A B : (ZMod 2)[X]) (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (h : IsCoprime A B) :
    (bezoutCof A B * B) %ₘ A = 1 := by
  obtain ⟨y, hy⟩ := bezoutCof_spec A B h
  have hz : A * y %ₘ A = 0 := (modByMonic_eq_zero_iff_dvd hA).mpr ⟨y, rfl⟩
  have h1' : (bezoutCof A B * B) %ₘ A = (bezoutCof A B * B + A * y) %ₘ A := by
    rw [add_modByMonic, hz, add_zero]
  rw [h1', add_comm (bezoutCof A B * B) (A * y)]
  have h2 : A * y + bezoutCof A B * B = 1 := by
    calc A * y + bezoutCof A B * B
        = bezoutCof A B * B + y * A := by ring
      _ = 1 := hy
  rw [h2]
  exact Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hA (by rw [natDegree_one]; omega)

theorem isCoprime_finset_prod {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (f : ι → (ZMod 2)[X]) (a : (ZMod 2)[X]) (h : ∀ j ∈ t, IsCoprime a (f j)) :
    IsCoprime a (∏ j ∈ t, f j) := by
  induction t using Finset.induction_on with
  | empty => simpa using (isCoprime_one_right : IsCoprime a 1)
  | insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- **A Bézout-cofactor form of the finset CRT splitting of `resInf`.** -/
theorem resInf_crt_split_bezout {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → (ZMod 2)[X])
    (hf : ∀ i ∈ s, (f i).Monic) (hdeg : ∀ i ∈ s, 1 ≤ (f i).natDegree)
    (cof : ι → (ZMod 2)[X])
    (hcof : ∀ i ∈ s, (cof i * ∏ j ∈ s.erase i, f j) %ₘ f i = 1)
    (hcpr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j))
    (N : (ZMod 2)[X]) :
    Char2Chowla.Part11.resInf N (∏ i ∈ s, f i) =
      ∑ i ∈ s, Char2Chowla.Part11.resInf (N * cof i) (f i) := by
  set A := ∏ i ∈ s, f i
  have hAmon : A.Monic := monic_prod_of_monic s f hf
  have hA1 : 1 ≤ A.natDegree := by
    obtain ⟨i₀, hi₀⟩ := hs
    rw [natDegree_prod_of_monic s f hf]
    have hle : (f i₀).natDegree ≤ ∑ j ∈ s, (f j).natDegree :=
      Finset.single_le_sum (f := fun j => (f j).natDegree) (fun j _ => Nat.zero_le _) hi₀
    have := hdeg i₀ hi₀
    omega
  set E := ∑ i ∈ s, cof i * ∏ j ∈ s.erase i, f j
  have hE : E %ₘ A = 1 :=
    Char2Chowla.Part17b.crt_idempotent_sum_eq_one_mod s hs f hf hdeg cof hcof hcpr
  have hEdvd : A ∣ E - 1 := by
    refine ⟨E /ₘ A, ?_⟩
    have hsplit : E = E %ₘ A + A * (E /ₘ A) := (modByMonic_add_div E A).symm
    rw [hE] at hsplit
    calc E - 1 = (1 + A * (E /ₘ A)) - 1 := by rw [← hsplit]
      _ = A * (E /ₘ A) := by ring
  obtain ⟨k, hk⟩ := hEdvd
  have hE' : E = A * k + 1 := by
    calc E = (E - 1) + 1 := by ring
      _ = A * k + 1 := by rw [hk]
  have hN : N = N * E + A * (N * k) := by
    calc N = N + (N * (A * k) + N * (A * k)) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = N * (A * k + 1) + N * (A * k) := by ring
      _ = N * E + A * (N * k) := by rw [← hE']; ring
  have hA0 : Char2Chowla.Part11.resInf (A * (N * k)) A = 0 :=
    Char2Chowla.Part17b.resInf_eq_zero_of_dvd hAmon hA1 ⟨N * k, rfl⟩
  have hres : Char2Chowla.Part11.resInf N A = Char2Chowla.Part11.resInf (N * E) A := by
    conv_lhs => rw [hN]
    rw [Char2Chowla.Part11.resInf_add, hA0, add_zero]
  have hNE : N * E = ∑ i ∈ s, N * cof i * ∏ j ∈ s.erase i, f j := by
    dsimp only [E]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hadd : ∀ (t : Finset ι) (g : ι → (ZMod 2)[X]),
      Char2Chowla.Part11.resInf (∑ i ∈ t, g i) A =
        ∑ i ∈ t, Char2Chowla.Part11.resInf (g i) A := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp [Char2Chowla.Part11.resInf_zero]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Char2Chowla.Part11.resInf_add, ih, Finset.sum_insert ha]
  rw [hres, hNE, hadd]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hAi : A = f i * ∏ j ∈ s.erase i, f j := (Finset.mul_prod_erase s f hi).symm
  by_cases hne : (s.erase i).Nonempty
  · have hAim : (∏ j ∈ s.erase i, f j).Monic :=
      monic_prod_of_monic _ f (fun j hj => hf j (Finset.mem_of_mem_erase hj))
    have hAi1 : 1 ≤ (∏ j ∈ s.erase i, f j).natDegree := by
      obtain ⟨j₀, hj₀⟩ := hne
      rw [natDegree_prod_of_monic _ f (fun j hj => hf j (Finset.mem_of_mem_erase hj))]
      have hle : (f j₀).natDegree ≤ ∑ j ∈ s.erase i, (f j).natDegree :=
        Finset.single_le_sum (f := fun j => (f j).natDegree) (fun j _ => Nat.zero_le _) hj₀
      have := hdeg j₀ (Finset.mem_of_mem_erase hj₀)
      omega
    rw [hAi]
    exact Char2Chowla.Part17b.resInf_mul_right (hf i hi) hAim (hdeg i hi) hAi1 (N * cof i)
  · have hempty : s.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hAeq : A = f i := by rw [hAi, hempty, Finset.prod_empty, mul_one]
    rw [hempty, Finset.prod_empty, mul_one, hAeq]

/-! ### The prime-power factors of `F₁ ^ 2` and of `F₁` -/

/-- The `P`-primary factor of `F₁ ^ 2`. -/
noncomputable def crtFactor1 (F₁ P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  P ^ (2 * Char2Chowla.Part17a.mult F₁ P)

/-- The `P`-primary factor of `F₁`. -/
noncomputable def crtFactor2 (F₁ P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  P ^ (Char2Chowla.Part17a.mult F₁ P)

/-- The Bézout cofactor of the `P`-primary factor of `F₁ ^ 2`. -/
noncomputable def crtCof1 (F₁ P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  bezoutCof (crtFactor1 F₁ P)
    (∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P, crtFactor1 F₁ j)

/-- The Bézout cofactor of the `P`-primary factor of `F₁`. -/
noncomputable def crtCof2 (F₁ P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  bezoutCof (crtFactor2 F₁ P)
    (∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P, crtFactor2 F₁ j)

theorem prod_crtFactor1 (F₁ : (ZMod 2)[X]) (hF : F₁ ≠ 0) :
    (∏ P ∈ Char2Chowla.Part17a.irredSupp F₁, crtFactor1 F₁ P) = F₁ ^ 2 := by
  unfold crtFactor1
  have h : (∏ P ∈ Char2Chowla.Part17a.irredSupp F₁,
        P ^ (2 * Char2Chowla.Part17a.mult F₁ P)) =
      (∏ P ∈ Char2Chowla.Part17a.irredSupp F₁,
        P ^ Char2Chowla.Part17a.mult F₁ P) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [mul_comm 2, pow_mul]
  rw [h, ← Char2Chowla.Part17a.eq_prod_irredSupp hF]

theorem prod_crtFactor2 (F₁ : (ZMod 2)[X]) (hF : F₁ ≠ 0) :
    (∏ P ∈ Char2Chowla.Part17a.irredSupp F₁, crtFactor2 F₁ P) = F₁ := by
  unfold crtFactor2
  exact (Char2Chowla.Part17a.eq_prod_irredSupp hF).symm

theorem crtFactor1_monic {F₁ P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) :
    (crtFactor1 F₁ P).Monic :=
  (Char2Chowla.Part17a.monic_of_ne_zero
    (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero).pow _

theorem crtFactor2_monic {F₁ P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) :
    (crtFactor2 F₁ P).Monic :=
  (Char2Chowla.Part17a.monic_of_ne_zero
    (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero).pow _

theorem crtFactor1_natDegree_pos {F₁ P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) :
    1 ≤ (crtFactor1 F₁ P).natDegree := by
  have hIrr : Irreducible P :=
    Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr
      (Char2Chowla.Part17a.prime_of_mem_irredSupp hP)
  have hpos : 0 < P.natDegree := Irreducible.natDegree_pos hIrr
  have hm : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero
  unfold crtFactor1
  rw [hm.natDegree_pow]
  have h1 : 1 ≤ 2 * Char2Chowla.Part17a.mult F₁ P := by
    have := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
    omega
  exact Nat.mul_le_mul h1 hpos

theorem crtFactor2_natDegree_pos {F₁ P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) :
    1 ≤ (crtFactor2 F₁ P).natDegree := by
  have hIrr : Irreducible P :=
    Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr
      (Char2Chowla.Part17a.prime_of_mem_irredSupp hP)
  have hpos : 0 < P.natDegree := Irreducible.natDegree_pos hIrr
  have hm : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero
  unfold crtFactor2
  rw [hm.natDegree_pow]
  exact Nat.mul_le_mul (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP) hpos

theorem prime_isCoprime_of_ne {P Q : (ZMod 2)[X]} (hP : Prime P) (hQ : Prime Q) (hne : P ≠ Q) :
    IsCoprime P Q := by
  have hIrr : Irreducible P := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hP
  exact ((hIrr.isRelPrime_iff_not_dvd).mpr
    (fun h => hne (Char2Chowla.Part17a.prime_dvd_prime_eq hP hQ h))).isCoprime

theorem crtFactor1_isCoprime {F₁ P Q : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) (hQ : Q ∈ Char2Chowla.Part17a.irredSupp F₁)
    (hne : P ≠ Q) : IsCoprime (crtFactor1 F₁ P) (crtFactor1 F₁ Q) :=
  (prime_isCoprime_of_ne (Char2Chowla.Part17a.prime_of_mem_irredSupp hP)
    (Char2Chowla.Part17a.prime_of_mem_irredSupp hQ) hne).pow_left.pow_right

theorem crtFactor2_isCoprime {F₁ P Q : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) (hQ : Q ∈ Char2Chowla.Part17a.irredSupp F₁)
    (hne : P ≠ Q) : IsCoprime (crtFactor2 F₁ P) (crtFactor2 F₁ Q) :=
  (prime_isCoprime_of_ne (Char2Chowla.Part17a.prime_of_mem_irredSupp hP)
    (Char2Chowla.Part17a.prime_of_mem_irredSupp hQ) hne).pow_left.pow_right

theorem crtCof1_modByMonic {F₁ P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) :
    (crtCof1 F₁ P * ∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P, crtFactor1 F₁ j) %ₘ
      crtFactor1 F₁ P = 1 := by
  have hcop : IsCoprime (crtFactor1 F₁ P)
      (∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P, crtFactor1 F₁ j) :=
    isCoprime_finset_prod _ _ _ (fun j hj =>
      crtFactor1_isCoprime hP (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm)
  exact bezoutCof_modByMonic _ _ (crtFactor1_monic hP) (crtFactor1_natDegree_pos hP) hcop

theorem crtCof2_modByMonic {F₁ P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁) :
    (crtCof2 F₁ P * ∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P, crtFactor2 F₁ j) %ₘ
      crtFactor2 F₁ P = 1 := by
  have hcop : IsCoprime (crtFactor2 F₁ P)
      (∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P, crtFactor2 F₁ j) :=
    isCoprime_finset_prod _ _ _ (fun j hj =>
      crtFactor2_isCoprime hP (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm)
  exact bezoutCof_modByMonic _ _ (crtFactor2_monic hP) (crtFactor2_natDegree_pos hP) hcop

theorem irredSupp_nonempty {F₁ : (ZMod 2)[X]} (hF : F₁ ≠ 0) (h1 : 1 ≤ F₁.natDegree) :
    (Char2Chowla.Part17a.irredSupp F₁).Nonempty := by
  by_contra hne
  have hempty : Char2Chowla.Part17a.irredSupp F₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hprod := Char2Chowla.Part17a.eq_prod_irredSupp hF
  rw [hempty, Finset.prod_empty] at hprod
  rw [hprod, natDegree_one] at h1
  omega

/-- **The CRT split of `resInf` over the irreducible support of `F₁`, at modulus `F₁ ^ 2`.** -/
theorem resInf_crt_factor1 (F₁ N : (ZMod 2)[X]) (hF : F₁ ≠ 0) (h1 : 1 ≤ F₁.natDegree) :
    Char2Chowla.Part11.resInf N (F₁ ^ 2) =
      ∑ P ∈ Char2Chowla.Part17a.irredSupp F₁,
        Char2Chowla.Part11.resInf (N * crtCof1 F₁ P) (crtFactor1 F₁ P) := by
  have h := resInf_crt_split_bezout (Char2Chowla.Part17a.irredSupp F₁)
    (irredSupp_nonempty hF h1) (crtFactor1 F₁)
    (fun _ hP => crtFactor1_monic hP) (fun _ hP => crtFactor1_natDegree_pos hP)
    (crtCof1 F₁) (fun _ hP => crtCof1_modByMonic hP)
    (fun _ hP _ hQ hne => crtFactor1_isCoprime hP hQ hne) N
  rw [prod_crtFactor1 F₁ hF] at h
  exact h

/-- **The CRT split of `resInf` over the irreducible support of `F₁`, at modulus `F₁`.** -/
theorem resInf_crt_factor2 (F₁ N : (ZMod 2)[X]) (hF : F₁ ≠ 0) (h1 : 1 ≤ F₁.natDegree) :
    Char2Chowla.Part11.resInf N F₁ =
      ∑ P ∈ Char2Chowla.Part17a.irredSupp F₁,
        Char2Chowla.Part11.resInf (N * crtCof2 F₁ P) (crtFactor2 F₁ P) := by
  have h := resInf_crt_split_bezout (Char2Chowla.Part17a.irredSupp F₁)
    (irredSupp_nonempty hF h1) (crtFactor2 F₁)
    (fun _ hP => crtFactor2_monic hP) (fun _ hP => crtFactor2_natDegree_pos hP)
    (crtCof2 F₁) (fun _ hP => crtCof2_modByMonic hP)
    (fun _ hP _ hQ hne => crtFactor2_isCoprime hP hQ hne) N
  rw [prod_crtFactor2 F₁ hF] at h
  exact h

/-! ### The squarefree support and the local pieces -/

theorem irredSupp_sqfreePart (F : (ZMod 2)[X]) :
    Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F) =
      (Char2Chowla.Part17a.irredSupp F).filter
        (fun P => Char2Chowla.Part17a.mult F P = 1) := by
  set S' := (Char2Chowla.Part17a.irredSupp F).filter
    (fun P => Char2Chowla.Part17a.mult F P = 1)
  have hprime' : ∀ p ∈ S'.val.map (fun P => P), Prime p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    exact Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hq).1
  have hsub : Subsingleton (ZMod 2)[X]ˣ :=
    Char2Chowla.Part17a.subsingleton_units_zmod2_poly
  have hnf : UniqueFactorizationMonoid.normalizedFactors
      (Char2Chowla.Part17a.sqfreePart F) = S'.val := by
    rw [Char2Chowla.Part17a.sqfreePart_eq_prod_filter]
    change UniqueFactorizationMonoid.normalizedFactors ((S'.val.map (fun P => P)).prod) = S'.val
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprime']
    exact Multiset.map_id' S'.val
  unfold Char2Chowla.Part17a.irredSupp
  rw [hnf]
  refine Finset.ext (fun P => ?_)
  rw [Multiset.mem_toFinset]
  rfl

theorem mem_irredSupp_sqfreePart {F P : (ZMod 2)[X]} :
    P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F) ↔
      P ∈ Char2Chowla.Part17a.irredSupp F ∧ Char2Chowla.Part17a.mult F P = 1 := by
  rw [irredSupp_sqfreePart, Finset.mem_filter]

theorem mult_eq_one_of_mem_irredSupp_sqfreePart {F₁ P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)) :
    Char2Chowla.Part17a.mult F₁ P = 1 :=
  (mem_irredSupp_sqfreePart.mp hP).2

theorem crtFactor1_sqfree {F₁ P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)) :
    crtFactor1 F₁ P = P ^ 2 := by
  unfold crtFactor1
  rw [mult_eq_one_of_mem_irredSupp_sqfreePart hP]

theorem crtFactor2_sqfree {F₁ P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)) :
    crtFactor2 F₁ P = P := by
  unfold crtFactor2
  rw [mult_eq_one_of_mem_irredSupp_sqfreePart hP, pow_one]

/-- The local CRT piece of `phiDF` at a prime `P`. -/
noncomputable def phiP (F₁ F₀ W P : (ZMod 2)[X]) : ZMod 2 :=
  Char2Chowla.Part11.resInf (numDF1 F₁ F₀ W * crtCof1 F₁ P) (crtFactor1 F₁ P) +
    Char2Chowla.Part11.resInf (numDF2 F₁ F₀ W * crtCof2 F₁ P) (crtFactor2 F₁ P)

/-- The squarefull-part CRT piece of `phiDF`. -/
noncomputable def phiH (F₁ F₀ W : (ZMod 2)[X]) : ZMod 2 :=
  ∑ P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
      (fun P => Char2Chowla.Part17a.mult F₁ P ≠ 1),
    (Char2Chowla.Part11.resInf (numDF1 F₁ F₀ W * crtCof1 F₁ P) (crtFactor1 F₁ P) +
      Char2Chowla.Part11.resInf (numDF2 F₁ F₀ W * crtCof2 F₁ P) (crtFactor2 F₁ P))

/-- **The CRT split of the global Double-Frobenius phase.** -/
theorem phiDF_crt_split (F₁ F₀ W : (ZMod 2)[X]) (hF : F₁ ≠ 0) (h1 : 1 ≤ F₁.natDegree) :
    phiDF F₁ F₀ W =
      phiH F₁ F₀ W +
        ∑ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          phiP F₁ F₀ W P := by
  rw [phiDF_eq_numDF, resInf_crt_factor1 F₁ _ hF h1, resInf_crt_factor2 F₁ _ hF h1]
  set g : (ZMod 2)[X] → ZMod 2 := fun P =>
    Char2Chowla.Part11.resInf (numDF1 F₁ F₀ W * crtCof1 F₁ P) (crtFactor1 F₁ P) +
      Char2Chowla.Part11.resInf (numDF2 F₁ F₀ W * crtCof2 F₁ P) (crtFactor2 F₁ P)
  have hlhs : (∑ P ∈ Char2Chowla.Part17a.irredSupp F₁,
        Char2Chowla.Part11.resInf (numDF1 F₁ F₀ W * crtCof1 F₁ P) (crtFactor1 F₁ P)) +
      (∑ P ∈ Char2Chowla.Part17a.irredSupp F₁,
        Char2Chowla.Part11.resInf (numDF2 F₁ F₀ W * crtCof2 F₁ P) (crtFactor2 F₁ P)) =
      ∑ P ∈ Char2Chowla.Part17a.irredSupp F₁, g P :=
    (Finset.sum_add_distrib).symm
  rw [hlhs]
  have hrhs1 : phiH F₁ F₀ W =
      ∑ P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
        (fun P => Char2Chowla.Part17a.mult F₁ P ≠ 1), g P := rfl
  have hrhs2 : (∑ P ∈ Char2Chowla.Part17a.irredSupp
        (Char2Chowla.Part17a.sqfreePart F₁), phiP F₁ F₀ W P) =
      ∑ P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
        (fun P => Char2Chowla.Part17a.mult F₁ P = 1), g P := by
    rw [irredSupp_sqfreePart]
    rfl
  have hsplit : (∑ P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
        (fun P => Char2Chowla.Part17a.mult F₁ P = 1), g P) +
      (∑ P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
        (fun P => Char2Chowla.Part17a.mult F₁ P ≠ 1), g P) =
      ∑ P ∈ Char2Chowla.Part17a.irredSupp F₁, g P :=
    Finset.sum_filter_add_sum_filter_not (Char2Chowla.Part17a.irredSupp F₁)
      (fun P => Char2Chowla.Part17a.mult F₁ P = 1) g
  rw [hrhs1, hrhs2, ← hsplit]
  exact add_comm _ _

/-! ## S9. The squarefull part `phiH` is `(A mod H, B mod H)`-local -/

theorem dvd_sub_mul {R : Type*} [CommRing R] {M a a' b b' : R}
    (ha : M ∣ a - a') (hb : M ∣ b - b') : M ∣ a * b - a' * b' := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨b * u + a' * v, ?_⟩
  calc a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
    _ = M * u * b + a' * (M * v) := by rw [hu, hv]
    _ = M * (b * u + a' * v) := by ring

theorem dvd_sub_add {R : Type*} [CommRing R] {M a a' b b' : R}
    (ha : M ∣ a - a') (hb : M ∣ b - b') : M ∣ (a + b) - (a' + b') := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u + v, ?_⟩
  calc (a + b) - (a' + b') = (a - a') + (b - b') := by ring
    _ = M * u + M * v := by rw [hu, hv]
    _ = M * (u + v) := by ring

theorem dvd_sub_self {R : Type*} [CommRing R] (M a : R) : M ∣ a - a := by simp

theorem dvd_sub_pow_two {R : Type*} [CommRing R] {M a a' : R} (ha : M ∣ a - a') :
    M ∣ a ^ 2 - a' ^ 2 := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u * (a + a'), ?_⟩
  calc a ^ 2 - a' ^ 2 = (a - a') * (a + a') := by ring
    _ = M * u * (a + a') := by rw [hu]
    _ = M * (u * (a + a')) := by ring

theorem dvd_sub_modByMonic_char2 (A H : (ZMod 2)[X]) : H ∣ A - A %ₘ H := by
  refine ⟨A /ₘ H, ?_⟩
  have h : A %ₘ H + H * (A /ₘ H) = A := modByMonic_add_div A H
  linear_combination -h

theorem pow_dvd_sqfullPart {F₁ P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁)
    (hm : Char2Chowla.Part17a.mult F₁ P ≠ 1) :
    P ^ Char2Chowla.Part17a.mult F₁ P ∣ Char2Chowla.Part17a.sqfullPart F₁ := by
  rw [Char2Chowla.Part17a.sqfullPart_eq_prod_filter]
  have hmem : P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
      (fun Q => Char2Chowla.Part17a.mult F₁ Q ≠ 1) :=
    Finset.mem_filter.mpr ⟨hP, hm⟩
  exact Finset.dvd_prod_of_mem (fun Q => Q ^ Char2Chowla.Part17a.mult F₁ Q) hmem

theorem crtFactor1_dvd_sqfullPart_sq {F₁ P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁)
    (hm : Char2Chowla.Part17a.mult F₁ P ≠ 1) :
    crtFactor1 F₁ P ∣ (Char2Chowla.Part17a.sqfullPart F₁) ^ 2 := by
  have hdvd : P ^ Char2Chowla.Part17a.mult F₁ P ∣ Char2Chowla.Part17a.sqfullPart F₁ :=
    pow_dvd_sqfullPart hP hm
  have hsq : (P ^ Char2Chowla.Part17a.mult F₁ P) ^ 2 ∣
      (Char2Chowla.Part17a.sqfullPart F₁) ^ 2 := pow_dvd_pow_of_dvd hdvd 2
  have hpow : crtFactor1 F₁ P = (P ^ Char2Chowla.Part17a.mult F₁ P) ^ 2 := by
    unfold crtFactor1
    rw [mul_comm 2, pow_mul]
  rw [hpow]
  exact hsq

theorem crtFactor2_dvd_sqfullPart {F₁ P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp F₁)
    (hm : Char2Chowla.Part17a.mult F₁ P ≠ 1) :
    crtFactor2 F₁ P ∣ Char2Chowla.Part17a.sqfullPart F₁ :=
  pow_dvd_sqfullPart hP hm

theorem numDF1_dvd_sub {F₀ F₀' W W' : (ZMod 2)[X]} (F₁ : (ZMod 2)[X])
    {M : (ZMod 2)[X]}
    (hB : M ∣ (Char2Chowla.Part5.split1 F₀) ^ 2 - (Char2Chowla.Part5.split1 F₀') ^ 2)
    (hW : M ∣ W - W') :
    M ∣ numDF1 F₁ F₀ W - numDF1 F₁ F₀' W' := by
  set B := Char2Chowla.Part5.split1 F₀
  set B' := Char2Chowla.Part5.split1 F₀'
  set D := Char2Chowla.Part5.split1 F₁
  set p := Polynomial.X * B ^ 2
  set p' := Polynomial.X * B' ^ 2
  set q := B ^ 4 + Polynomial.X * D ^ 4
  set q' := B' ^ 4 + Polynomial.X * D ^ 4
  have hB4 : M ∣ B ^ 4 - B' ^ 4 := by
    have h2 : M ∣ (B ^ 2) ^ 2 - (B' ^ 2) ^ 2 := dvd_sub_pow_two hB
    have h3 : (B ^ 2) ^ 2 = B ^ 4 := by ring
    have h4 : (B' ^ 2) ^ 2 = B' ^ 4 := by ring
    rw [h3, h4] at h2
    exact h2
  have hq : M ∣ q - q' :=
    dvd_sub_add hB4 (dvd_sub_self M (Polynomial.X * D ^ 4))
  have hp : M ∣ p - p' := dvd_sub_mul (dvd_sub_self M Polynomial.X) hB
  have hpq : M ∣ p * q - p' * q' := dvd_sub_mul hp hq
  have hpqW : M ∣ (p * q) * W - (p' * q') * W' := dvd_sub_mul hpq hW
  have hnum : numDF1 F₁ F₀ W = (p * q) * W := rfl
  have hnum' : numDF1 F₁ F₀' W' = (p' * q') * W' := rfl
  rw [hnum, hnum']
  exact hpqW

theorem numDF2_dvd_sub {F₀ F₀' W W' : (ZMod 2)[X]} (F₁ : (ZMod 2)[X])
    {M : (ZMod 2)[X]}
    (hB : M ∣ (Char2Chowla.Part5.split1 F₀) ^ 2 - (Char2Chowla.Part5.split1 F₀') ^ 2)
    (hW : M ∣ W - W') :
    M ∣ numDF2 F₁ F₀ W - numDF2 F₁ F₀' W' := by
  set B := Char2Chowla.Part5.split1 F₀
  set B' := Char2Chowla.Part5.split1 F₀'
  set D := Char2Chowla.Part5.split1 F₁
  set r := Polynomial.X ^ 2 * D ^ 2
  set t := Polynomial.X * D ^ 2
  set q := B ^ 4 + Polynomial.X * D ^ 4
  set q' := B' ^ 4 + Polynomial.X * D ^ 4
  have hB4 : M ∣ B ^ 4 - B' ^ 4 := by
    have h2 : M ∣ (B ^ 2) ^ 2 - (B' ^ 2) ^ 2 := dvd_sub_pow_two hB
    have h3 : (B ^ 2) ^ 2 = B ^ 4 := by ring
    have h4 : (B' ^ 2) ^ 2 = B' ^ 4 := by ring
    rw [h3, h4] at h2
    exact h2
  have hq : M ∣ q - q' :=
    dvd_sub_add hB4 (dvd_sub_self M (Polynomial.X * D ^ 4))
  have hW2 : M ∣ W ^ 2 - W' ^ 2 := dvd_sub_pow_two hW
  have hrq : M ∣ r * q - r * q' := dvd_sub_mul (dvd_sub_self M r) hq
  have hrW : M ∣ (r * q) * W ^ 2 - (r * q') * W' ^ 2 := dvd_sub_mul hrq hW2
  have htB : M ∣ t * B ^ 2 - t * B' ^ 2 := dvd_sub_mul (dvd_sub_self M t) hB
  have htW : M ∣ (t * B ^ 2) * W - (t * B' ^ 2) * W' := dvd_sub_mul htB hW
  have hsum : M ∣ ((r * q) * W ^ 2 + (t * B ^ 2) * W) -
      ((r * q') * W' ^ 2 + (t * B' ^ 2) * W') := dvd_sub_add hrW htW
  have hnum : numDF2 F₁ F₀ W = (r * q) * W ^ 2 + (t * B ^ 2) * W := rfl
  have hnum' : numDF2 F₁ F₀' W' = (r * q') * W' ^ 2 + (t * B' ^ 2) * W' := rfl
  rw [hnum, hnum']
  exact hsum

theorem split1_sq_dvd_of_sq_dvd {F₀ F₀' M : (ZMod 2)[X]}
    (hF₀ : M ^ 2 ∣ F₀ - F₀') :
    M ^ 2 ∣ (Char2Chowla.Part5.split1 F₀) ^ 2 -
      (Char2Chowla.Part5.split1 F₀') ^ 2 := by
  have hd : (F₀ - F₀').derivative =
      (Char2Chowla.Part5.split1 F₀) ^ 2 - (Char2Chowla.Part5.split1 F₀') ^ 2 := by
    have h1' : F₀ = (Char2Chowla.Part5.split0 F₀) ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 F₀) ^ 2 :=
      Char2Chowla.Part5.frobenius_split_exists F₀
    have h2' : F₀' = (Char2Chowla.Part5.split0 F₀') ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 F₀') ^ 2 :=
      Char2Chowla.Part5.frobenius_split_exists F₀'
    calc (F₀ - F₀').derivative
        = ((Char2Chowla.Part5.split0 F₀) ^ 2 +
            Polynomial.X * (Char2Chowla.Part5.split1 F₀) ^ 2 -
            ((Char2Chowla.Part5.split0 F₀') ^ 2 +
              Polynomial.X * (Char2Chowla.Part5.split1 F₀') ^ 2)).derivative := by
            conv_lhs => rw [h1', h2']
      _ = (Char2Chowla.Part5.split1 F₀) ^ 2 -
            (Char2Chowla.Part5.split1 F₀') ^ 2 := by
            rw [derivative_sub, Char2Chowla.Part2.double_frobenius_derivative,
              Char2Chowla.Part2.double_frobenius_derivative]
  rw [← hd]
  obtain ⟨k, hk⟩ := hF₀
  refine ⟨k.derivative, ?_⟩
  rw [hk, derivative_mul, Char2Chowla.Part2.char2_deriv_sq, zero_mul, zero_add]

/-- **The squarefull-part phase `phiH` only depends on `(F₀ mod H², W mod H²)`.** -/
theorem phiH_congr {F₁ F₀ F₀' W W' : (ZMod 2)[X]}
    (hF₀ : (Char2Chowla.Part17a.sqfullPart F₁) ^ 2 ∣ F₀ - F₀')
    (hW : (Char2Chowla.Part17a.sqfullPart F₁) ^ 2 ∣ W - W') :
    phiH F₁ F₀ W = phiH F₁ F₀' W' := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hderiv : H ^ 2 ∣ (Char2Chowla.Part5.split1 F₀) ^ 2 -
      (Char2Chowla.Part5.split1 F₀') ^ 2 := split1_sq_dvd_of_sq_dvd hF₀
  have hdH : H ∣ H ^ 2 := dvd_pow_self H (by decide : 2 ≠ 0)
  have hderiv1 : H ∣ (Char2Chowla.Part5.split1 F₀) ^ 2 -
      (Char2Chowla.Part5.split1 F₀') ^ 2 := dvd_trans hdH hderiv
  have hW1 : H ∣ W - W' := dvd_trans hdH hW
  unfold phiH
  refine Finset.sum_congr rfl (fun P hP => ?_)
  have hm : Char2Chowla.Part17a.mult F₁ P ≠ 1 := (Finset.mem_filter.mp hP).2
  have hmem : P ∈ Char2Chowla.Part17a.irredSupp F₁ := (Finset.mem_filter.mp hP).1
  have hd1 : crtFactor1 F₁ P ∣ H ^ 2 := crtFactor1_dvd_sqfullPart_sq hmem hm
  have hd2 : crtFactor2 F₁ P ∣ H := crtFactor2_dvd_sqfullPart hmem hm
  have hN1 : crtFactor1 F₁ P ∣ numDF1 F₁ F₀ W * crtCof1 F₁ P -
      numDF1 F₁ F₀' W' * crtCof1 F₁ P :=
    dvd_trans hd1 (dvd_sub_mul (numDF1_dvd_sub F₁ hderiv hW) (dvd_sub_self (H ^ 2) _))
  have hN2 : crtFactor2 F₁ P ∣ numDF2 F₁ F₀ W * crtCof2 F₁ P -
      numDF2 F₁ F₀' W' * crtCof2 F₁ P :=
    dvd_trans hd2 (dvd_sub_mul (numDF2_dvd_sub F₁ hderiv1 hW1) (dvd_sub_self H _))
  have hm1 : (crtFactor1 F₁ P).Monic := crtFactor1_monic hmem
  have hm2 : (crtFactor2 F₁ P).Monic := crtFactor2_monic hmem
  have hp1 : 1 ≤ (crtFactor1 F₁ P).natDegree := crtFactor1_natDegree_pos hmem
  have hp2 : 1 ≤ (crtFactor2 F₁ P).natDegree := crtFactor2_natDegree_pos hmem
  rw [Char2Chowla.Part17b.resInf_eq_of_dvd_sub hm1 hp1 hN1,
    Char2Chowla.Part17b.resInf_eq_of_dvd_sub hm2 hp2 hN2]

/-- **The squarefull-part phase `phiH` is `(split0 F₀ mod H, split1 F₀ mod H)`-local.** -/
theorem phiH_modByMonic (F₁ F₀ W : (ZMod 2)[X]) :
    phiH F₁ F₀ W =
      phiH F₁
        ((Char2Chowla.Part5.split0 F₀ %ₘ Char2Chowla.Part17a.sqfullPart F₁) ^ 2 +
          Polynomial.X *
            (Char2Chowla.Part5.split1 F₀ %ₘ Char2Chowla.Part17a.sqfullPart F₁) ^ 2) W := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  set A := Char2Chowla.Part5.split0 F₀
  set B := Char2Chowla.Part5.split1 F₀
  set A' := A %ₘ H
  set B' := B %ₘ H
  have hA : H ^ 1 ∣ A - A' := by rw [pow_one]; exact dvd_sub_modByMonic_char2 A H
  have hB : H ^ 1 ∣ B - B' := by rw [pow_one]; exact dvd_sub_modByMonic_char2 B H
  have hlift := Char2Chowla.Part2.double_frobenius_congruence_lift H A A' B B' 1 hA hB
  have hF₀ : H ^ 2 ∣ (A ^ 2 + Polynomial.X * B ^ 2) - (A' ^ 2 + Polynomial.X * B' ^ 2) :=
    hlift.1
  have hsplit : F₀ = A ^ 2 + Polynomial.X * B ^ 2 :=
    Char2Chowla.Part5.frobenius_split_exists F₀
  have hdvd : H ^ 2 ∣ F₀ - (A' ^ 2 + Polynomial.X * B' ^ 2) := by
    rw [hsplit]
    exact hF₀
  exact phiH_congr hdvd (dvd_sub_self (H ^ 2) W)

/-! ## S10. Status

Delivered in this module (every proof is complete, with no proof placeholders):

* Target 1 (general-shift involution shear and Walsh bounds): `chiLocal_shearS`,
  `chiPfield_eq_shear`, `shearS_adjoint`, `walshChiPfield_eq`, `walshChiPfield_abs_le`,
  `walshChiPfield_l1_two_thirds`, `chiP_eq_chiPfield`, `walshChiP_eq_walshChiPfield`,
  `walsh_chiP_abs_le`, `walsh_chiP_l1_two_thirds`.
* Target 2.1: `resInf_mul_deriv_sq_eq_resInf_deriv` (with the auxiliary
  `derivative_derivative_zmod2`, `resInf_eq_trE`, `resInf_sq_eq_trE`).
* Target 2.2: `phiDF_crt_split`, `phiH_congr`, `phiH_modByMonic`.
* Target 3.1: `squarefree_frob_iff_isCoprime`, `muZMod2_frob_eq_zero_of_not_isCoprime`.

Not delivered here (deferred):

* Target 2.3 `phiP_eq_localPhiSimple` and Target 3.2 `phiDF_crt_factorization_conditional`.
  The two residue-trace identifications `resInf_eq_trE` / `resInf_sq_eq_trE` proved above are
  the exact tool needed for the first of these: they convert
  `phiP F₁ F₀ W P = resInf (N₁ · cof₁ P) (P ^ 2) + resInf (N₂ · cof₂ P) P` into
  `trE (mk P (N₁') / D ^ 4 + mk P N₂ / D ^ 2)`, whose equality with
  `localPhiSimple P F₁ (split0 F₀) (split1 F₀)` is a pure Artin--Schreier calculation
  in `AdjoinRoot P` (verified numerically over 1 924 cases).
-/

end Char2Chowla.Part17c
