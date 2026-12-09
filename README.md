# Elementary Full-Space Fixed-$q$ Chowla Cancellation over $\mathbb{F}_{2^r}[T]$

[![Part I · Main Elementary Engine (This Repo)](https://img.shields.io/badge/Part_I_%C2%B7_Main_Elementary_Engine-This_Repo-1f6feb?style=for-the-badge&logo=github)](https://github.com/CappuChira/fq-char2-full-chowla-collapse)
[![Part II · Companion: Monodromy & 2-adic Spectrum](https://img.shields.io/badge/Part_II_%C2%B7_Monodromy_%26_2--adic_Spectrum-Companion_Repo-8957e5?style=for-the-badge&logo=github)](https://github.com/CappuChira/fq-char2-chowla-monodromy)
[![Char-3/9 Sibling · fq-char3-chowla-legendre](https://img.shields.io/badge/Char--3%2F9_Sibling-fq--char3--chowla--legendre-2da44e?style=for-the-badge&logo=github)](https://github.com/CappuChira/fq-char3-chowla-legendre)

> [!IMPORTANT]
> **Two-Repository Characteristic-2 Chowla Program (Part I ↔ Part II)**
>
> | Repository | Role & Method | Unique Contributions | Lean 4.36 Scope |
> | :--- | :--- | :--- | :--- |
> | **Part I — [`fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse) *(this repo)*** | Purely elementary Frobenius splitting + 3-step norm annihilation + $T$-duality (zero $\ell$-adic geometry) | Strongest global rates: all-order arbitrary-shift $\mu$-Chowla over every $\mathbb{F}_{2^r}[T]$ (`Parts 1–28c`: $O_{q,\mathbf{h}}(n^{-1})$; extended via `Part29a–30c` to $O_{q,\mathbf{h}}((\log n)^2/n^2)$, prime-fibre $L^1$, moving-shift Goldbach/BDH & Gowers $U^s$ doubling), complete general-$L$ $\lambda$-Chowla, and 4 Crown-Jewel applications | **135 `Part*.lean` modules, 1,487 `#print axioms` declarations** in `AxiomsCheck.lean` |
> | **Part II — [`fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy) *(companion repo)*** | Independent geometric monodromy & fine local $2$-adic spectral companion (branched from `v1.1.1`) | Independent theories **not in Part I**: universal compact-group Cartan coset fourth-moment gap $\tau_4(K,f) \ge 2$, exact higher-order $2$-adic Walsh calculus ($\bmod 2^{m+k+1}$), closed-form base-$4$ carry automata, Deligne/Laumon + order-$3$ complex reflection monodromy, $2s=4,6,8$ spectral invariants ($J_4, J_6$), and $\theta \in [2/3, 1)$ reversal-duality AP probes | **10 modules, 218 Lean 4.36 theorems** + 30+ Python probes |
>
> ```mermaid
> flowchart LR
>     F["Frobenius Splitting: F = F0^2 + T F1^2 (Char 2 Foundation)"]
>     P1["Part I: fq-char2-full-chowla-collapse (Elementary Global Engine, 135 Lean Modules)"]
>     P2["Part II: fq-char2-chowla-monodromy (Monodromy & 2-Adic Local Spectrum, 218 Theorems)"]
>     F -->|"3-Step Annihilation + T-Duality (All Shifts, Exp 1 -> Exp 2)"| P1
>     F -->|"Cartan tau4 >= 2 + Base-4 Automaton + Order-3 Reflections"| P2
>     P1 <-->|"Pinned v1.1.1 Base & Independent Geometric Cross-Checks"| P2
> ```
>
> *Sibling odd-characteristic project:* [`fq-char3-chowla-legendre`](https://github.com/CappuChira/fq-char3-chowla-legendre) proves unconditional characteristic-3/9 Legendre–Möbius cancellation (`597` Lean 4.36 theorems).

[Manuscript PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [XiaoGuo v2.1 review](XIAOGUO_REVIEW.md) · [Part 29–30 notes](docs/PART29_30_EXP2_NOTES.md)

Lean 4.36 unconditionally checks **1,438 headline theorems across 128 modules (`Parts 1–28c`)** — further extended by recent PRs `#1` and `#3` (`Part29a–Part30c`, [notes](docs/PART29_30_EXP2_NOTES.md)) to **135 `Part*.lean` modules and 1,487 `#print axioms` declarations** (adding the $T$-dual $O_{q,\mathbf{h}}((\log n)^2/n^2)$ exponent-2 breakthrough, prime-fibre $L^1$ averages, uniform moving-shift Goldbach/BDH, and all-order Gowers $U^s$ doubling) — with zero `sorry`, zero `admit`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`. Highlights include:

- **Complete arbitrary-order, arbitrary-shift $\mu$ Chowla over every $\mathbb{F}_{2^r}[T]$ (`Part24*`, `Part27*`)**: explicit exponent-$1$ bound $O_{q,\mathbf{h}}(1/n)$ for every $r \ge 1$ (down to $q = 2$), every $n \ge 1$, every order $L \ge 1$, and every fixed tuple of pairwise distinct shifts (including arbitrary mixed shifts), using pure characteristic-$2$ Berlekamp--Dalén trace phases with zero $\ell$-adic cohomology, zero Weil--Deligne bounds, and zero Chebotarev input.
- **Four Crown-Jewel consequences for $\mu$ over $\mathbb{F}_2[T]$ (`Part25a1–25d3`, 27 modules, 202 checks)**: odd-degree isotropic and anisotropic short-interval bounds, bounded-ANF Boolean phase / Sarnak disjointness, pointwise arithmetic progressions and level-$1$ Barban--Davenport--Halberstam (BDH) variance $O_{\mathbf{h}}(2^{R-n} + 1/n)$, and all-order Gowers $U^s$ uniformity with a polynomial-coefficient generalized von Neumann inequality.
- **Complete general-$L$ Liouville $\lambda$ Chowla over $\mathbb{F}_2[T]$ (`Part28a1–28c`, 5 modules, 29 checks)**: *Quadratic-Dilation Gauge Invariance* + Global Dilated-Shift AP Möbius Chowla yield the unconditional explicit exponent-$1$ bound $O_{\mathbf{h}}(1/n)$ for $\prod_{i=1}^L \lambda(F + h_i)$ for every $L \ge 1$, every pairwise distinct shift tuple $\mathbf{h}$, and every $n \ge 1$.
- **One-point Liouville $\lambda$ Crown Jewels B, C, D and Frobenius-box square density (`Part26a–26p`, 16 modules, 77 checks)**: bounded-ANF Sarnak $O(2^{d_{\mathrm{ANF}}}/(n+1))$, pointwise additive-class/AP decay $O(1/(n+1))$, level-$1$ BDH variance $O(2^{R-n} + \sqrt{R+1}/(n+1))$, all-order Gowers $U^s$ uniformity + polynomial generalized von Neumann, and exact Frobenius-box square-divisor density $2^{-2\deg d}$.
- **Four pure-stdlib Python verification suites**: `run_all_fast.py` (13/13 smoke suites), `verify_part9_liouville_lambda.py`, `verify_part10_general_f2r.py`, and `verify_part11_global_liouville.py` — all passing with `0` mismatches across $\mathbb{F}_2, \mathbb{F}_4, \mathbb{F}_8$.

**2026 frontier context.**
- **Integer ordinary-average Chowla (`openai/math` Family 007, Oct 2026):** The [OpenAI Family 007 preprint and 1,539-module Lean 4 formalization](https://github.com/openai/math/blob/main/lean/docs/007.md) establish unconditional two-point ($k = 2$) ordinary-average Liouville/Chowla cancellation over $\mathbb{Z}$ along fixed nonproportional affine forms at rate $O(X/(\log X)^c)$ for an unspecified absolute constant $c > 0$. The integer ordinary-average problem at higher orders $k \ge 3$ remains open. Here, over every characteristic-$2$ polynomial ring $\mathbb{F}_{2^r}[T]$, we obtain **explicit exponent $1$** ($O_{q,\mathbf{h}}(n^{-1}) = O_{q,\mathbf{h}}(1/\log_q X)$ for $X = q^n$) for **all orders $L \ge 1$** and arbitrary pairwise distinct shifts by a completely elementary argument.
- **Classical RH and Dirichlet GRH (`lsernau/grh-lean`, Nov 2026):** Levent Alpöge released a complete Lean 4 formalization of the classical Riemann Hypothesis and Dirichlet GRH, independently confirmed by the Lean FRO and Mathlib Initiative to compile under standard axioms (with human peer review ongoing). Accordingly, we do not treat RH/GRH as unproven conjectures or frame unconditionality against GRH as our main selling point; our distinct contributions are a **human-readable, completely elementary proof** (no $\ell$-adic cohomology or large-scale machine search), **minimal field $q = 2$**, **explicit exponent $1$**, **all orders $L \ge 1$** for both $\mu$ (over every $\mathbb{F}_{2^r}[T]$) and $\lambda$ (over $\mathbb{F}_2[T]$), and a lightweight self-contained 128-module Lean 4.36 library.

---

## Plain-Language Overview

Over a finite field $\mathbb{F}_q$ ($q = 2^r$, $r \ge 1$), the polynomial Möbius function $\mu(F)$ assigns $+1$ to a squarefree polynomial with an even number of monic irreducible factors, $-1$ to one with an odd number, and $0$ if $F$ has a repeated factor; the completely multiplicative Liouville function assigns $\lambda(F) = (-1)^{\Omega(F)}$ counting irreducible factors with multiplicity ($\lambda(0) = 0$). The **Chowla conjecture** predicts that the values $\mu(F + h_1), \dots, \mu(F + h_L)$ (and likewise $\lambda(F + h_1), \dots, \lambda(F + h_L)$) decorrelate as the degree $n = \deg F \to \infty$.

In odd characteristic, fixed-$q$ Chowla theorems require large fields (e.g. $q > p^2 k^2 e^2$ in Sawin--Shusterman 2022) and $\ell$-adic cohomology, while characteristic $2$ had previously been proved only in the opposite large-$q$ limit ($q \to \infty$ at fixed degree $n > 2$, Carmon 2015). Klurman--Mangerel--Teräväinen (2023) proved two-point **logarithmic** Chowla over arbitrary $\mathbb{F}_q[T]$. Here we turn characteristic $2$ into an algebraic engine via the unique Frobenius splitting $F(T) = F_0(T)^2 + T F_1(T)^2$:

1. **Quadratic Collapse (Sections 3–4)**: Along cosets $F_0 = R + F_1 Q$ of codimension $\kappa = m - d_1$, every even-order $2s$-point Möbius product $\prod_{j=1}^{2s} \mu(F_Q + h_j^2)$ collapses to an exact $\mathbb{F}_2$-quadratic function of $Q$, evaluated by Dickson's theorem.
2. **Double-Frobenius Localization & Fibre van der Corput (Sections 5–6)**: Splitting a second time ($F_0 = A^2 + T B^2$, $F_1 = C^2 + T D^2$) reduces the local two-point phase at simple primes $P \parallel F_1$ to a pure cubic rational function whose $2$D Walsh transform is evaluated explicitly by cubic root counts, yielding exact mean $\le \frac{5}{9} - \frac{1}{9q_P}$ and, via shifted local bounds $W(8)$ / $W_d$ and fibre van der Corput, elementary $O(n^{-1})$ cancellation for all binary Cases A--D and all $2^d$-point square hypercubes.
3. **Three-Step Frobenius-Norm Annihilation & Arbitrary Shifts over Every $\mathbb{F}_{2^r}[T]$ (Section 8)**: Forcing differencing shifts into the Frobenius-norm subgroup annihilates the local cubic phase in three steps at exponent $\alpha = 1$ (zero Weil/Deligne input). Multi-fibre van der Corput + two-linear-form polynomial Selberg sieve close **all orders $L \ge 1$ and all pairwise distinct shifts** at $O_{q,\mathbf{h}}(n^{-1})$ over every $\mathbb{F}_{2^r}[T]$, using pure characteristic-$2$ Berlekamp--Dalén trace phases in `Part27*`.
4. **Four Crown-Jewel Consequences for $\mu$ (Section 9)**: Short intervals and anisotropic Frobenius boxes, bounded-ANF Boolean phases / Sarnak disjointness, pointwise arithmetic progressions and level-$1$ BDH variance, and all-order Gowers $U^s$ uniformity + polynomial generalized von Neumann (`Part25*`).
5. **Quadratic-Dilation Gauge Invariance & General-$L$ Liouville $\lambda$ Chowla (Section 10)**: Expanding $\lambda(F) = \sum_{d^2 \mid F} \mu(F/d^2)$ over CRT-compatible tuples $\mathbf{d}$ with $\operatorname{lcm}_i d_i = D_{\mathrm{lcm}}$ produces quadratic dilations $(D_{\mathrm{lcm}}/d_i)^2$ whose distortion of the local Double-Frobenius phase has ANF degree $\le 2$ and vanishes identically under the existing three-step differencing engine with **zero extra Cauchy--Schwarz steps** (`Part28*`). Combined with one-point pullback/truncation arguments (`Part26*`), this resolves complete general-$L$ $\lambda$ Chowla and one-point $\lambda$ Crown Jewels B/C/D over $\mathbb{F}_2[T]$.

**Polymath8-style Notation (Section 2).** Immediately after Section 1, [paper/main.tex](paper/main.tex) provides a dedicated **Notation and Conventions** section and three-column Master Table (modeled on Polymath8, `arXiv:1402.0811`) enforcing strict single-meaning symbol disambiguation throughout: $\kappa$ for slice codimension, $S_{\mathrm{sqf}}$ for the squarefull part of $F_1$, $H_0, H_1$ for Frobenius-box widths, $d_{\mathrm{ANF}}$ for Boolean ANF degree, $M$ and $R = \deg M$ for AP/BDH moduli, $D_{\mathrm{lcm}} = \operatorname{lcm}_i d_i$ for square-divisor lcms, and $T$ for the polynomial indeterminate in prose (`X` reserved for Lean names).

---

## Main Proved Theorems

Let $q = 2^r$ ($r \ge 1$, **including $q = 2$**), let $\mathcal{M}_n(\mathbb{F}_q)$ denote monic degree-$n$ polynomials ($|\mathcal{M}_n(\mathbb{F}_q)| = q^n$), and let $\mathcal{F}_{m, d_1}(\mathbb{F}_q) := \{F = F_0^2 + T F_1^2 \in \mathcal{M}_{2m}(\mathbb{F}_q) : \deg F_1 \le d_1\}$ ($|\mathcal{F}_{m, d_1}| = q^{m+d_1+1}$).

| Theorem | Family & Scope | Proved Quantitative Rate | Lean 4.36 Modules |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** | Full $\mathcal{M}_n(\mathbb{F}_q)$ Binary $\mu$ Chowla (Cases A--D & affine translates, even & odd $n$) | $\ll_{q,h} n^{-1}$ *(elementary, zero $\varepsilon$)* | `Part17a–21b` ($\mathbb{F}_2$), subsumed over all $\mathbb{F}_{2^r}$ by `Part27*` |
| **Theorem 1.2(i)** | Full $\mathcal{M}_n(\mathbb{F}_q)$ $2^d$-Hypercube & $4$-Point Parallelogram $\mu$ Chowla (all $d \ge 1$, all $n \ge 1$) | $\ll_{q,\mathcal{V}} n^{-1}$ *(elementary, zero Chebotarev/Weil)* | `Part22a1–22b3` ($\mathbb{F}_2$), subsumed over all $\mathbb{F}_{2^r}$ by `Part27*` |
| **Theorem 1.2(ii)** | Spectral $L^1$-Plancherel comparison rate for $2^d$-hypercubes ($c_2 = \frac{43}{108}$, $c_3 = \frac{39299}{139968}$; uses function-field Chebotarev) | $\ll_{q,\mathcal{V},\varepsilon} n^{-(1-c_d)+\varepsilon}$ | Prose + `Part16` conditional assembly |
| **Theorem 1.3(i)–(iii)** | Even-order $2s$-point $\mu$ Chowla on derivative-bounded slices $\mathcal{F}_{m, \lfloor \theta m \rfloor}$ ($\theta \in (\frac{1}{2}, 1)$), $\mathcal{F}_{m, m-\kappa}$ (exact density $q^{1-\kappa}$, two-term bound for $1 \le \kappa \le (m - H_{\max})/2$, single-term for $\kappa \le m/3$), and odd-shift dual $\mathcal{F}_{m, d_1}^{\mathrm{odd}}$ | $O_{q,\mathbf{h},s}(m^{C_s} q^{-\min(\theta-\frac{1}{2}, \frac{1-\theta}{2}) m})$; two-term $O(m^2 q^{-(m/2-\kappa)} + m^{\sqrt{6s}-1} q^{-\kappa/2})$ | `Part23a1–23b3` ($\mathbb{F}_2$) |
| **Corollary 1.4** | Even Rademacher moments & $2^{-(L-1)}$ antipodal sign-pattern equidistribution on $\mathcal{F}_{m,\lfloor\theta m\rfloor}^{\mathrm{adm}}$ (all $L \ge 1$, positive density $c_q(\mathbf{h}) > 0$; exact at $L = 1$) | Exponentially small error in $m$ | `Part23c1–23c2` ($\mathbb{F}_2$) |
| **Theorem 1.5** *(Thm 8.19)* | **Complete Arbitrary-Shift Characteristic-$2$ $\mu$ Chowla over every $\mathbb{F}_{2^r}[T]$** — all $q = 2^r$ ($r \ge 1$), all $L \ge 1$, all pairwise distinct (including mixed) shifts $\mathbf{h}$, all $n \ge 1$ | $\dfrac{1}{q^n}\sum_{F_1}\left|\sum_{F_0}\prod_{j=1}^L \mu(F_0^2+TF_1^2+h_j)\right| \ll_{q,\mathbf{h}} n^{-1}$ | **`Part24a1–24b2`** ($\mathbb{F}_2$) & **`Part27a1–27b2D`** (every finite char-$2$ field $K$ + `GaloisField 2 r`) |
| **Section 9** *(Thms 9.1–9.8)* | **Four Crown-Jewel Consequences for $\mu$ over $\mathbb{F}_2[T]$**: (A) odd-degree isotropic/anisotropic short intervals; (B) bounded-ANF Sarnak $O(2^{d_{\mathrm{ANF}}}/n)$ & additive polynomial phases; (C) pointwise APs & level-$1$ BDH $O(2^{R-n} + 1/n)$; (D) all-order Gowers $U^s = O(n^{-1/2^{s-1}})$ & polynomial generalized von Neumann | Explicit polynomial rates in $n$ | **`Part25a1–25d3`** (27 modules, 202 checks) |
| **Theorem 1.6(i)** *(Thm 10.4)* | **Complete General-$L$ Liouville $\lambda$ Chowla over $\mathbb{F}_2[T]$** — all $L \ge 1$, all pairwise distinct $\mathbf{h} \in \mathbb{F}_2[T]^L$, all $n \ge 1$, via Quadratic-Dilation Gauge Invariance + Global Dilated-Shift AP $\mu$ Chowla | $\dfrac{1}{2^n}\sum_{F_1}\left|\sum_{F_0}\prod_{j=1}^L \lambda(F_0^2+TF_1^2+h_j)\right| \ll_{\mathbf{h}} n^{-1}$ | **`Part28a1–28c`** (5 modules, 29 checks) |
| **Theorem 1.6(ii)** *(Thm 10.5)* | **One-Point Liouville $\lambda$ Crown Jewels B, C, D & Frobenius-Box Square Density** over $\mathbb{F}_2[T]$ | Bounded-ANF $O(2^{d_{\mathrm{ANF}}}/(n+1))$; APs $O(1/(n+1))$; BDH $O(2^{R-n}+\sqrt{R+1}/(n+1))$; all-order $U^s \to 0$ + gen. von Neumann; exact density $2^{-2\deg d}$ | **`Part26a–26p`** (16 modules, 77 checks) |

---

## Honest Scope Boundaries & Open Gaps

1. **Four explicit open gaps for the Liouville function $\lambda$ (Subsection 10.5):**
   - *Arbitrary-center Frobenius-box short intervals / anisotropic boxes for $\lambda$*: `Part26p` proves exact density $2^{-2\deg d}$ for $d^2 \mid (u^2 + Tv^2)$ in $0$-centered boxes, whereas for an arbitrary center $F_*$ the quotient set $\{G : d^2 G \in F_* + \mathrm{Box}\}$ is a Frobenius box only when $d^2 \mid F_*$.
   - *Shifted ($L \ge 2$) Crown Jewels B, C, D for $\lambda$*: `Part28*` proves full-space general-$L$ $\lambda$ Chowla, while `Part26*` certifies Crown Jewels B, C, D only for $L = 1$ (and combining `thm_liouville_poly_generalized_von_neumann` with `liouville_gowers_all_orders` into a standalone quantitative configuration corollary is not separately packaged in Lean).
   - *General $\mathbb{F}_{2^r}[T]$ ($r \ge 2$) Liouville $\lambda$ formalization*: `Part27*` covers every finite char-$2$ field for $\mu$, whereas `Part28*` currently targets $\mathbb{F}_2[T]$ (with $\mathbb{F}_4[T]$ cross-checked computationally in `verify_part9_liouville_lambda.py`).
   - *Sharpening the $\lambda$ BDH error to $O(2^{R-n} + 1/n)$*: `Part26o` controls the divisor weight $\tau_R(U)$ via Cauchy--Schwarz against $\|\lambda_n\|_{U^2}^4$, giving $O(2^{R-n} + \sqrt{R+1}/(n+1))$ rather than the $O(2^{R-n} + 1/n)$ proved for $\mu$ in `Part25c3`.
2. **Characteristic-$2$ binary Goldbach slices**: Along $F_0 = R + F_1 Q$, the diagonal $N_1 = F_1$ collapses $\mu(N - F_Q)$ to a delta-like support of high ANF degree, while generic $N_1 \neq F_1$ exhibits full single-point ANF degree.
3. **Slice caveats**: No density improvement over $q^{1-\kappa}$ in Theorem 1.3(ii); single-term bound holds only for $1 \le \kappa \le m/3$; Artin--Schreier reciprocity (Section 7) requires $\deg F_0 = m$ (even branch) and simple zeros for the closed dual form; the observed breakdown witnesses $\kappa = g + 10$ (even) and $\kappa = g_{\mathrm{odd}} + 8$ (odd) are finite-family witnesses, not proved universal cut-offs.
4. **Chebotarev/Weil isolation**: Effective function-field Chebotarev enters *only* the limiting constants $c_d$ ($d \ge 2$) of the spectral comparison rate Theorem 1.2(ii); Theorems 1.1, 1.2(i), 1.3, 1.5, 1.6, Section 9, and Section 10 are completely elementary.

**Companion Monodromy & $2$-Adic Local Spectral Repository (Part II):** The independent geometric monodromy route (Deligne/Laumon Fourier transform, order-$3$ complex reflection groups, universal Cartan coset fourth-moment gap $\tau_4(K,f) \ge 2$, exact higher-order $2$-adic Walsh calculus $\bmod 2^{m+k+1}$, closed-form base-$4$ carry automata, $2s=4,6,8$ spectral invariants $J_4, J_6$, and $\theta \in [2/3,1)$ reversal-duality AP probes) is maintained in [**Part II: `fq-char2-chowla-monodromy`**](https://github.com/CappuChira/fq-char2-chowla-monodromy) (`218` Lean 4.36 theorems + `30+` pure-Python probes).

---

## Empirical Verification Census (4 Pure-Stdlib Python Suites)

All scripts in `python/` use pure-stdlib Python 3.10+ (`python -B -I`), cross-checking Berlekamp factorization parity against distinct-degree factorization with **zero mismatches**:

```bash
# 1. Core 13-suite fast smoke runner (EXIT=0)
python -B -I python/run_all_fast.py

# 2. Part 9: Liouville lambda square divisors, Frobenius-box density, BDH, Gowers U^2/U^3 (F_2 & F_4)
python -B -I python/verify_part9_liouville_lambda.py

# 3. Part 10: General F_{2^r}[T] (F_2, F_4, F_8) Berlekamp-Dalen phases, 3-step annihilation, Chowla sweeps
python -B -I python/verify_part10_general_f2r.py

# 4. Part 11: Global dilated-shift mu -> lambda CRT budget, Quadratic-Dilation Gauge Invariance & Chowla decay
python -B -I python/verify_part11_global_liouville.py
```

Three levels of evidence are strictly separated (Section 11.1 of the manuscript): **(i) Proved** analytical/algebraic theorems (and Lean-certified closures); **(ii) Exact rational/integer verification on stated finite populations** across `run_all_fast.py` (13 suites, including `verify_arbitrary_shift_chowla.py` with 282,181 checks, `verify_supercritical_and_doublefrob.py` with 36,020 checks, `verify_odd_order_and_mixed_slices.py` with 16,279 checks, `verify_odd_shifts_caseCD.py`, `verify_exponent_one_and_hypercubes.py`, `verify_exact_walsh_and_full_parseval.py`, and `verify_fruit1_r2_fixes.py`), `verify_part9_liouville_lambda.py`, `verify_part10_general_f2r.py`, and `verify_part11_global_liouville.py`; and **(iii) Floating-point DP / fitted exponents** (`wave82a`, `wave82b`), explicitly flagged as numerical diagnostics rather than proofs.

---

## Lean 4.36 Scope: 128 Modules, 1,438 Audited Headline Theorems

The `lean/Char2Chowla` project builds cleanly on `leanprover/lean4:v4.36.0` with `lake --wfail build` (zero errors, zero warnings) and passes `python -B -I lean/verify_axioms.py` across **128 `Part*.lean` modules (`Parts 1–28c`)** and **1,438 `#print axioms` checks** in `lean/Char2Chowla/AxiomsCheck.lean` (zero `sorry`, zero `admit`, zero `sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler`; every declaration uses only a subset of `{propext, Classical.choice, Quot.sound}`):

| Check `#` | Modules | Count | Certified Mathematical Scope |
| ---: | :--- | ---: | :--- |
| `1–115` | `Part1QuadraticCollapse`–`Part8WittHenselMod8` | 8 mods, 115 checks | Frobenius-split squarefreeness, Dickson theorem, Double-Frobenius 2D Walsh $\le 4q_P$, $2s$-point polarization & Rademacher identities, half-space Parseval ($\frac{2}{3}$), Stickelberger--Dalén bridge, Witt--Hensel mod-8 lifts |
| `116–1091` | `Part9`–`Part24b2` | 60 mods, 976 checks | Unconditional mod-8 Stickelberger--Swan--Dalén (`Part13`), coset Chowla (`Part15*`), full-space Case A at $n^{-1/6+\varepsilon}$ / $n^{-1/3+\varepsilon}$ / $n^{-4/9+\varepsilon}$ (`Part17*`–`Part18*`), elementary exponent-$1$ binary Cases A--D (`Part19*`–`Part21b`), $2^d$-hypercube Theorem 1.2(i) (`Part22*`), Theorem 1.3(i)–(iii) & Corollary 1.4 (`Part23*`), and complete arbitrary-order, arbitrary-shift $\mu$ Chowla over $(\mathbb{Z}/2\mathbb{Z})[X]$ (`Part24a1–24b2`) |
| `1092–1293` | `Part25a1`–`Part25d3` | 27 mods, 202 checks | Four Crown-Jewel consequences for $\mu$ over $\mathbb{F}_2[T]$: (A) short intervals & anisotropic boxes (`Part25a*`, 29), (B) bounded-ANF Sarnak & polynomial phases (`Part25b*`, 43), (C) pointwise APs & level-$1$ BDH $O(2^{R-n}+1/n)$ (`Part25c*`, 107), (D) all-order Gowers $U^s$ & polynomial generalized von Neumann (`Part25d*`, 23) |
| `1294–1332` | `Part27a1`–`Part27b2D` | 12 mods, 39 checks | **Complete arbitrary-shift $\mu$ Chowla over every finite char-$2$ field $K$** (`GaloisField 2 r`, all $r \ge 1$): pure char-$2$ Berlekamp--Dalén trace phases (zero mod-8 lifts), uniform-in-$q$ Rankin/Selberg/multi-fibre VdC, `thm_complete_char2_chowla_full_Fq` & `thm_complete_char2_chowla_corr_Fq` |
| `1333–1409` | `Part26a`–`Part26p` | 16 mods, 77 checks | **One-point Liouville $\lambda$ Crown Jewels B, C, D & Frobenius-box square density** over $\mathbb{F}_2[T]$: square-divisor identity, bounded-ANF Sarnak (`Part26e`), additive classes & APs (`Part26g`), level-$1$ BDH $O(2^{R-n}+\sqrt{R+1}/(n+1))$ (`Part26n–o`), all-order Gowers $U^s$ (`Part26j–m`) + polynomial generalized von Neumann (`Part26f`), and exact density $2^{-2\deg d}$ (`Part26i, p`) |
| `1410–1438` | `Part28a1`–`Part28c` | 5 mods, 29 checks | **Complete general $L \ge 1$ Liouville $\lambda$ Chowla over $\mathbb{F}_2[T]$**: CRT compatible-tuple degree budget & count (`Part28a1`), Quadratic-Dilation Gauge Invariance (`Part28b1–b2`), Global Dilated-Shift AP $\mu$ Chowla (`Part28b3`), and `thm_complete_char2_liouville_chowla_full` / `_corr` (`Part28c`) |

---

## Repository Layout

```text
fq-char2-full-chowla-collapse/
├── README.md
├── XIAOGUO_REVIEW.md                            # XiaoGuo v2.1 dual-axis self-audit (C before L, V2+V3)
├── LICENSE
├── CITATION.cff
├── .gitignore
├── paper/
│   ├── main.tex                                 # 78-page Polymath8-style master manuscript (Sections 1-11)
│   ├── main.pdf                                 # Freshly compiled PDF (Tectonic / XeTeX + BibTeX, 0 errors, 0 overfulls)
│   └── refs.bib                                 # Verified published & 2026 frontier references
├── lean/
│   ├── lean-toolchain                           # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                            # Lake project (Char2Chowla + AxiomsCheck)
│   ├── Char2Chowla.lean                         # Root library import (128 Part*.lean modules)
│   ├── verify_axioms.py                         # Release gate: compile + 1,438 #print axioms audit
│   └── Char2Chowla/
│       ├── Part1QuadraticCollapse.lean ... Part24b2CompleteChar2Chowla.lean   # 68 core modules (1,091 checks)
│       ├── Part25a1AffineFibreSlicing.lean ... Part25d3PolyGenVonNeumann.lean # 27 Crown-Jewel mu modules (202 checks)
│       ├── Part26aLiouvilleSquareDivisors.lean ... Part26pFrobeniusBoxSquareDivisors.lean # 16 lambda modules (77 checks)
│       ├── Part27a1FrobSplitAndMobiusFq.lean ... Part27b2DCompleteChowlaFq.lean           # 12 general-Fq modules (39 checks)
│       ├── Part28a1LiouvilleDecomp.lean ... Part28cCompleteLiouvilleChowla.lean           # 5 general-L lambda modules (29 checks)
│       └── AxiomsCheck.lean                     # #print axioms audit on all 1,438 headline theorems
└── python/
    ├── run_all_fast.py                          # Fast verification runner (13 suites, EXIT=0)
    ├── verify_part9_liouville_lambda.py         # Part 9: Liouville lambda suite (F_2 & F_4)
    ├── verify_part10_general_f2r.py             # Part 10: General F_{2^r}[T] suite (F_2, F_4, F_8)
    ├── verify_part11_global_liouville.py        # Part 11: Global dilated-shift mu -> lambda suite
    └── ...                                      # Individual verifiers & numerical probes
```

---

## Standalone Reproduction Instructions

```bash
# 1. Pure-stdlib Python verification suites (Python 3.10+, isolated mode)
python -B -I python/run_all_fast.py
python -B -I python/verify_part9_liouville_lambda.py
python -B -I python/verify_part10_general_f2r.py
python -B -I python/verify_part11_global_liouville.py

# 2. Lean 4.36.0 full build (128 modules) and 1,438-theorem axioms audit
cd lean && lake --wfail build
python -B -I verify_axioms.py

# Or against an external built Mathlib Lake project:
python -B -I lean/verify_axioms.py --mathlib-project <path-to-built-lake-project>

# 3. Compile LaTeX manuscript (Tectonic or pdflatex + bibtex)
cd paper && tectonic main.tex
# or: pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Contact

- **Author:** HY Wang (Northeast Agricultural University, NEAU)
- **Email:** `mianyuanchaofanhenhaochi@neau.edu.cn`

## License

MIT License. See `LICENSE`.
