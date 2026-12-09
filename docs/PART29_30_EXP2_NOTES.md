# Part 29a–30a Technical Notes: Exponent-2 Characteristic-2 Chowla, Prime-Fibre Averages, Global Walsh $L^\infty$, Gowers $U^2$ Doubling, and Quadratic ANF Disjointness over $\mathbb{F}_{2^r}[X]$

## 1. Scope and Relationship to Upstream `Part27*`

The upstream modules `Char2Chowla.Part27a1`–`Char2Chowla.Part27b2D` (in `CappuChira/fq-char2-full-chowla-collapse`) establish the unconditional arbitrary-shift characteristic-2 Chowla conjecture at exponent $1$,
$$\mathrm{fullSpaceFibreL1K}(K, h, n) \le \frac{C_{L,h,q}}{n}, \qquad |\mathrm{fullSpaceCorrK}(K, h, n)| \le \frac{C_{L,h,q}}{n},$$
for every finite field $K$ of characteristic $2$ ($|K| = q = 2^r$, $r \ge 1$), every $L \ge 1$, and every injective tuple $h : \mathrm{Fin}\,L \to K[X]$.

The five new modules `Part29a`–`Part29d` and `Part30a` build directly on `Part27a1`–`Part27b2D` (without modifying any existing file in `Part1`–`Part28c`) to upgrade the quantitative decay across every finite characteristic-2 field $K$:

| Result | Previous (`Part25*` / `Part27*`) | New (`Part29d` / `Part30a`) |
|---|---|---|
| Full-space $L^1$ fibre Chowla (`fullSpaceFibreL1K`) | $O_{L,h,q}(1/n)$ (`Part27b2D`) | $O_{L,h,q}((\log n)^2 / n^2)$ |
| Full-space ordinary Chowla (`fullSpaceCorrK`) | $O_{L,h,q}(1/n)$ (`Part27b2D`) | $O_{L,h,q}((\log n)^2 / n^2)$ |
| Prime-fibre $L^1$ average over $\mathcal{I}_m$ | — | $O_{L,h,q}((\log m)/m)$ |
| Uniform quadratic ANF ($d_{\mathrm{ANF}} \le 2$) Sarnak (`fullSpacePhaseFibreL1K`, `fullSpacePhaseCorrK`) | $O_h(1/n)$ over $\mathbb{F}_2[X]$ (`Part25b2`) | $O_{L,h,q}((\log n)^2 / n^2)$ over every $\mathbb{F}_{2^r}[X]$ |
| Uniform global Walsh $L^\infty$ (`fullSpaceWalshFibreL1K`, `fullSpaceWalshCorrK`) | $O_h(1/n)$ over $\mathbb{F}_2[X]$ (`Part25b2`) | $O_{L,h,q}((\log n)^2 / n^2)$ over every $\mathbb{F}_{2^r}[X]$ |
| Gowers $U^2$ norm on $V_n = \mathrm{degreeLT}\,K\,n$ (`gowersU2Pow4K^(1/4)`) | $O_h(n^{-1/2})$ over $\mathbb{F}_2[X]$ (`Part25d2`) | $O_{L,h,q}((\log n)/n)$ over every $\mathbb{F}_{2^r}[X]$ |

---

## 2. Proof Architecture of `Part29a`–`Part29d` ($T$-Duality + $2\times 2$ Quadrant $L^2$ Method)

### 2.1 Frobenius-Split $2 \times 2$ Quadrant $L^2$ Decomposition

Write a monic degree-$n$ polynomial in its Frobenius decomposition $F = F_0^2 + X F_1^2$:
- **Even degree $n = 2m$**: $F_0 \in S_1 := \mathcal{M}_m$ (monic of degree $m$), $F_1 \in S_0 := V_m = \mathrm{degreeLT}\,K\,m$.
- **Odd degree $n = 2m+1$**: $F_1 \in S_1 := \mathcal{M}_m$, $F_0 \in S_0 := V_{m+1}$.

Define the signed correlation kernel $M(x, y) := \prod_{j=1}^L \mu_K(F(x,y) + h_j) \in \{-1, 0, 1\}$. We partition the row space $S_1$ into good/bad rows via $E_1 \subset S_1$ and the column space $S_0$ into good/bad columns via $E_0 \subset S_0$, each avoiding high prime-band divisors, large squarefull parts, Rankin tails, and degree drops, with explicit density bounds
$$\delta_1 := \frac{|E_1|}{|S_1|} \le C_\delta \frac{\log m}{m}, \qquad \delta_0 := \frac{|E_0|}{|S_0|} \le C_\delta \frac{\log m}{m}.$$

The abstract Finset/Real splitting lemma (`Part29c1.quadrant_l1_le_of_good_and_l2`) decomposes the $L^1$ fibre average into three terms:
$$\frac{1}{|S_1||S_0|} \sum_{x \in S_1} \left|\sum_{y \in S_0} M(x, y)\right| \le \underbrace{\frac{1}{|S_1||S_0|} \sum_{x \in S_1 \setminus E_1} \left|\sum_{y \in S_0} M(x, y)\right|}_{\text{Step 1: good rows}} + \underbrace{\delta_1 \delta_0}_{\text{bad} \times \text{bad}} + \underbrace{\sqrt{\delta_1 \cdot \mathrm{Gram}_{L^2}(S_0 \setminus E_0)}}_{\text{Step 2: bad} \times \text{good}},$$
where the normalized Gram $L^2$ average over good columns is
$$\mathrm{Gram}_{L^2}(S_0 \setminus E_0) := \frac{1}{|S_1| |S_0|^2} \sum_{x \in S_1} \left(\sum_{y \in S_0 \setminus E_0} M(x, y)\right)^2 = \frac{1}{|S_0|^2} \sum_{y, y' \in S_0 \setminus E_0} \left(\frac{1}{|S_1|} \sum_{x \in S_1} M(x, y) M(x, y')\right).$$

- **Step 1 (good rows)** applies the `Part27b2CS` multi-fibre VdC bound with arbitrary-power threshold `vdcExpThreshold` ($A_1 = 3$), yielding $O(m^{-3})$.
- **Bad $\times$ bad** is immediately $\delta_1 \delta_0 = O((\log m)^2 / m^2)$.
- **Step 2 (bad $\times$ good)** swaps summation in $\mathrm{Gram}_{L^2}$. Outside a diagonal + cross-pair GCD exceptional set (`HasBadCrossGcdK`) of density $O(m^{-4})$, every good pair $(y, y')$ gives a $2L$-shift $T$-dual inner sum bounded by $O(m^{-A_2})$ with $A_2 = 4$, so $\mathrm{Gram}_{L^2} = O(m^{-4})$ and
  $$\sqrt{\delta_1 \cdot \mathrm{Gram}_{L^2}} = O\!\left(\sqrt{\frac{\log m}{m} \cdot \frac{1}{m^4}}\right) = O\!\left(\frac{\sqrt{\log m}}{m^{5/2}}\right) \ll \frac{(\log m)^2}{m^2}.$$

### 2.2 Prime-Fibre $L^1$ Average over Monic Irreducibles $\mathcal{I}_m$

For odd degree $n = 2m+1$, restricting the outer average from $\mathcal{M}_m$ to the set of monic irreducibles $\mathcal{I}_m \subset \mathcal{M}_m$ (with $|\mathcal{M}_m| / |\mathcal{I}_m| = q^m / I_q(m) \le 2m$) and applying Cauchy–Schwarz (`Part29c1.prime_fibre_l1_le_of_l2`) directly to the same odd-degree $\mathrm{Gram}_{L^2} = O(m^{-4})$ bound yields
$$\frac{1}{I_q(m)} \sum_{P \in \mathcal{I}_m} \frac{|\mathrm{oddFibreSumK}(h, m, P)|}{q^{m+1}} \le \delta_0 + \sqrt{\frac{|\mathcal{M}_m|}{|\mathcal{I}_m|} \cdot \mathrm{Gram}_{L^2}} \le C_\delta \frac{\log m}{m} + \sqrt{2m \cdot \frac{C_{L^2}}{m^4}} = O_{L,h,q}\!\left(\frac{\log m}{m}\right).$$

### 2.3 Exact $T$-Duality, Local Pullback Invariance, and Selberg-Free 3-Case $Q_*$ Selector

In Step 2, the inner sum varies the $X$-weighted coordinate $H$ while fixing the even-shift modulus $G = F_0 + u_a$ (for odd $n$, directly; for even $n$, after leading-coefficient Cauchy–Schwarz splitting into sub-boxes). Because $X$ may or may not divide $G$, two exact characteristic-2 $T$-duality identities govern $\mu_K$ (`Part29b` §1):
- **Type $\sharp$ ($X \nmid G$)**: $\mu_K(G^2 + X H^2) = -\mu_K(X G^2 + (X H)^2)$, with linear pullback `tdualLinearK γ false (δ₁, δ₂) = (C γ * X * δ₁, C γ * X * δ₂)` and Frobenius-norm scaling $\gamma^2 X^2$.
- **Type $*$ ($X \mid G$, $G = X G'$)**: $\mu_K(X^2 G'^2 + X H^2) = -\mu_K(H^2 + X G'^2)$, with linear pullback `tdualLinearK γ true (δ₁, δ₂) = (C γ * X * δ₂, C γ * δ₁)` and Frobenius-norm scaling $\gamma^2 X$.

In `Part29a` (implementing Lemma 2.1), for every monic irreducible $P \neq X$ and every $\gamma \in K^\times$, both pullbacks:
1. preserve the local Frobenius-norm subgroup $Y_{\mathrm{FN}}(P)$ (`subgroupFNK`);
2. preserve 3-step cubic annihilation of the local phase (`chiMultiPK_tdual`);
3. induce bijections on $(K[X]/P)^2$ (`tdualAffineEquivAdjoinRootK`, `tdualAffineEquivDegreeLTK`), hence leave the local Walsh $L^\infty$ bound verbatim invariant (`abs_localWalshK_deltaList_chiMultiPK_tdual_le`);
4. combine via injective CRT Fourier completion and stabilizer counting to give `prop_multifibre_vdc_tdual_Fq`.

In `Part29c1`, the target-modulus selection avoids any Selberg-sieve step by using a **3-case $Q_*$ selector** (`exists_three_case_target_K`: Case 2 with $\omega_* = 1$, Case 4 with $\omega_* = 2$, or Case 3 finding a divisor inside the target degree window) paired with greedy bin packing `card_greedyBinPackK_le_two_mul_M` ($t \le 2 M_{\mathrm{cnt}}$, supporting both $t_1 \le 2L$ in Step 1 and $t_2 \le 4L$ in Step 2).

---

## 3. Zero-Extra-Step Quadratic ANF, Global Walsh $L^\infty$, and Gowers $U^2$ Doubling (`Part30a`)

A Boolean phase $\Phi : K[X] \to \mathbb{F}_2$ satisfies `HasANFDegLeTwoK Φ` (ANF degree $d_{\mathrm{ANF}} \le 2$) iff its 3rd discrete derivative vanishes identically:
$$\forall\, d_1, d_2, d_3, x \in K[X], \qquad \sum_{\varepsilon \in \{0,1\}^3} \Phi(x + \varepsilon_1 d_1 + \varepsilon_2 d_2 + \varepsilon_3 d_3) = 0.$$

On any Frobenius fibre (and on every $T$-dual sub-box), the polynomial $F$ is an $\mathbb{F}_2$-affine function of the inner coordinate. Therefore the pulled-back phase still has $\deg_{\mathbb{F}_2} \le 2$ in Step 1 (and drops to $\deg_{\mathbb{F}_2} \le 1$ in the Step-2 Gram pair difference). Because both the direct (`Part27b1`) and $T$-dual (`Part29a`) multi-fibre VdC engines perform $k_{\mathrm{st}} = 3t+1 \ge 1$ outer subgroup CS steps plus $1$ final $Y_{\mathrm{FN}}(Q_*)$ CS step ($3t+2 \ge 2$ total differences), the iterated difference reduces any $\deg_{\mathbb{F}_2} \le 2$ phase to a constant $\pm 1$ independent of $x$ and cancels identically in $|\cdot|$ with **zero extra VdC steps** (even at $t = 0$). Because the cancellation is purely algebraic and independent of $\Phi$, the entire Step-1, Step-2 $T$-dual Gram $L^2$, and $2 \times 2$ quadrant machinery runs unchanged and produces constants **uniform over all $\Phi$ with `HasANFDegLeTwoK Φ`**.

Two immediate consequences follow inside `Part30a`:
1. **Global Additive / Walsh $L^\infty$ Exponent-2 Bound**: every additive homomorphism $\gamma : K[X] \to^+ \mathbb{F}_2$ satisfies `HasANFDegLeTwoK γ` (`hasANFDegLeTwoK_of_addMonoidHom`), giving
   $$\sup_{\gamma : K[X] \to^+ \mathbb{F}_2} |\mathrm{fullSpaceWalshCorrK}(K, h, n, \gamma)| \le C_{L,h,q} \frac{(\log n)^2}{n^2}.$$
2. **Gowers $U^2$ Norm Exponent Doubling**: on $V_n = \mathrm{degreeLT}\,K\,n$ (identified with $\mathcal{M}_n$ via $x \mapsto X^n + x$), exact discrete Walsh–Fourier Parseval (`parseval_walshCorr_le_one`, `gowersU2Pow4K_eq_sum_walshCorr_pow_four`) gives
   $$\|g\|_{U^2(V_n)}^4 = \sum_{\gamma \in \widehat{V_n}} |\widehat{g}(\gamma)|^4 \le \|\widehat{g}\|_{L^\infty}^2 \sum_{\gamma \in \widehat{V_n}} |\widehat{g}(\gamma)|^2 \le \left(C_{L,h,q} \frac{(\log n)^2}{n^2}\right)^2 \cdot 1,$$
   whence
   $$\|g\|_{U^2(V_n)} = \big(\mathrm{gowersU2Pow4K}(K, h, n)\big)^{1/4} \le C'_{L,h,q} \frac{\log n}{n}.$$

---

## 4. Lean 4 Module & Headline Theorem Map

All five new modules live under `lean/Char2Chowla/`, depend directly on upstream `Char2Chowla.Part27*` (`Part27b1MultiFibreVdCFq` and `Part27b2DCompleteChowlaFq`), and use strictly the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

| Module | Role |
|---|---|
| `Char2Chowla.Part29aTDualLocalAndVdCFq` | Mixed $\lambda \in \{1, X\}$ $T$-dual linear/affine pullbacks, $Y_{\mathrm{FN}}(P)$ invariance, 3-step cubic annihilation, mod-$P$ bijections, local Walsh $L^\infty$ invariance, CRT completion, `prop_multifibre_vdc_tdual_Fq` |
| `Char2Chowla.Part29bTDualSubBoxAndCRTFq` | Exact Type $\sharp$/Type $*$ $\mu_K$ $T$-duality, even-part shift grouping, multi-fibre $T$-dual CRT split, normalized even/odd Gram inner sums, cross-pair GCD union bounds |
| `Char2Chowla.Part29c1GoodSetsAndPackingFq` | Arbitrary-power ($O(m^{-A})$) VdC bounds, Selberg-free 3-case $Q_*$ selector, greedy bin packing ($t \le 2 M_{\mathrm{cnt}}$), bad-row/bad-column density bounds, Step-1 good-row $O(m^{-A})$ bounds, abstract $2 \times 2$ quadrant & prime-fibre $L^2$ inequalities |
| `Char2Chowla.Part29dQuadrantExp2AssemblyFq` | $T$-dual split construction, Step-2 Gram $L^2 = O(m^{-4})$ bounds, asymptotic parameter choice, full $2 \times 2$ quadrant assembly, 9 headline theorems (`K`, `GaloisField 2 r`, `ZMod 2`) |
| `Char2Chowla.Part30aGlobalWalshU2Fq` | Zero-extra-step quadratic ANF (`HasANFDegLeTwoK`) VdC & Gram $L^2$ assembly, uniform global Walsh $L^\infty$ exponent-2 theorems, discrete Walsh–Fourier Parseval on `degreeLT K n`, Gowers $U^2$ exponent doubling, 14 headline theorems (`K`, `GaloisField 2 r`, `ZMod 2`) |

### Headline Theorems Audited in `Char2Chowla/AxiomsCheck.lean` (23 declarations)

- **`Char2Chowla.Part29d` (9)**:
  - `thm_exp2_fibreL1_char2_chowla_Fq`, `thm_exp2_corr_char2_chowla_Fq`, `cor_prime_fibre_char2_chowla_Fq`
  - `cor_exp2_fibreL1_GaloisField`, `cor_exp2_corr_GaloisField`, `cor_exp2_prime_fibre_GaloisField`
  - `cor_exp2_fibreL1_F2`, `cor_exp2_corr_F2`, `cor_exp2_prime_fibre_F2`
- **`Char2Chowla.Part30a` (14)**:
  - `thm_exp2_quad_anf_even_large_m_Fq`, `thm_exp2_quad_anf_odd_large_m_Fq`, `thm_exp2_quad_anf_fibreL1_Fq`, `thm_exp2_quad_anf_sarnak_Fq`
  - `thm_exp2_walsh_fibreL1_Fq`, `thm_exp2_walsh_linfty_Fq`, `thm_exp2_gowers_u2_pow4_Fq`, `thm_exp2_gowers_u2_Fq`
  - `cor_exp2_walsh_linfty_GaloisField`, `cor_exp2_walsh_linfty_ZMod2`
  - `cor_exp2_gowers_u2_GaloisField`, `cor_exp2_gowers_u2_ZMod2`
  - `cor_exp2_quad_anf_sarnak_GaloisField`, `cor_exp2_quad_anf_sarnak_ZMod2`

---

## 5. Verification

- **Lean 4.36.0 build**: `lake --wfail build` inside `lean/` compiles all 133 `Part*` modules plus `Char2Chowla` and `AxiomsCheck` with 0 errors and 0 warnings.
- **Axiom gate**: `python -B -I verify_axioms.py` inside `lean/` confirms 0 occurrences of `sorry`/`admit` across all 133 part files and verifies all 1,461 `#print axioms` declarations depend only on `{propext, Classical.choice, Quot.sound}` (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`).
- **Python numerical verification**: `python -B -I python/verify_part29_exp2_quadrant.py` verifies exact $T$-duality and sub-box $\Phi^\infty$ constancy over $\mathbb{F}_2[T]$ and $\mathbb{F}_4[T]$, $Y_{\mathrm{FN}}(P)$ / 3-step cubic annihilation / Walsh $L^\infty$ invariance, greedy $Q_*$ selection & bin packing on 10,000 random tuples + 8 adversarial partitions (0 failures), and exact 4-quadrant norms for $n = 10, \dots, 16$.
